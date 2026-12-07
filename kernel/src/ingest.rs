//! Reading export lines.
//!
//! A reader thread cuts the input into line-aligned blocks for the caller.
//! [`Exact`] reads the layouts lean4export writes for nearly every line;
//! [`decode`] reads any line into a typed [`Record`].
use crate::{error::Error, json};
use num_bigint::BigUint;
use std::io::Read;
use std::sync::mpsc;

type Result<T> = std::result::Result<T, Error>;

/// An export index: almost always a small natural, but the format allows any.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) enum Index {
    Small(u64),
    Big(Box<BigUint>),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum NamePart {
    Str(Box<str>),
    Num(BigUint),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum LevelRecord {
    Succ(Index),
    Param(Index),
    Max(Index, Index),
    IMax(Index, Index),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum ExprRecord {
    BVar(u32),
    Sort(Index),
    Const(Index, Box<[Index]>),
    App(Index, Index),
    /// A binder: its name, whether it is a lambda, domain and body.
    Binder(Index, bool, Index, Index),
    /// A let: its name, type, value and body.
    Let(Index, Index, Index, Index),
    Proj(Index, u32, Index),
    Nat(BigUint),
    Str(Box<str>),
    MData(Index),
}

pub(crate) enum Record<'a> {
    Name(Index, Index, NamePart),
    Level(Index, LevelRecord),
    Expr(Index, ExprRecord),
    /// Any other record (metadata or a declaration).
    Other(json::Value<'a>),
}

pub(crate) fn index(v: json::Value<'_>) -> Result<Index> {
    Ok(match v.as_natural()? {
        Ok(n) => Index::Small(n),
        Err(n) => Index::Big(Box::new(n)),
    })
}

fn index_field(v: json::Value<'_>, key: &str) -> Result<Index> {
    index(v.field(key)?)
}

/// `v` as an object whose members are exactly `keys`.
pub(crate) fn exactly<'a>(v: json::Value<'a>, keys: &[&str]) -> Result<json::Value<'a>> {
    if v.len() != keys.len() || keys.iter().any(|k| v.get(k).is_none()) {
        return Err(format!("expected an object with exactly the members {keys:?}").into());
    }
    Ok(v)
}

fn pair(v: json::Value<'_>) -> Result<(Index, Index)> {
    let elements: Vec<_> = v.elements()?.collect();
    if elements.len() != 2 {
        return Err("expected a pair of universe indices".into());
    }
    Ok((index(elements[0])?, index(elements[1])?))
}

/// Decode one line. Records other than names, universes and expressions are
/// returned as [`Record::Other`] for the caller to interpret.
#[inline(never)]
pub(crate) fn decode<'a>(doc: &'a mut json::Document, line: &'a str) -> Result<Record<'a>> {
    let v = doc.parse(line)?;
    let key = |k: &str| v.get(k);
    let (Some(id), kind) = (
        key("in").or(key("il")).or(key("ie")),
        if key("in").is_some() {
            0
        } else if key("il").is_some() {
            1
        } else {
            2
        },
    ) else {
        return Ok(Record::Other(v));
    };
    if v.len() != 2 {
        return Err("record must contain exactly one constructor and its index".into());
    }
    let id = index(id)?;
    match kind {
        0 => {
            let (prefix, part) = if let Some(s) = key("str") {
                let s = exactly(s, &["pre", "str"])?;
                (
                    s.field("pre")?,
                    NamePart::Str(s.field("str")?.as_str()?.into()),
                )
            } else if let Some(s) = key("num") {
                let s = exactly(s, &["pre", "i"])?;
                let i = match s.field("i")?.as_natural()? {
                    Ok(n) => BigUint::from(n),
                    Err(n) => n,
                };
                (s.field("pre")?, NamePart::Num(i))
            } else {
                return Err("unknown name constructor".into());
            };
            Ok(Record::Name(id, index(prefix)?, part))
        }
        1 => {
            let level = if let Some(a) = key("succ") {
                LevelRecord::Succ(index(a)?)
            } else if let Some(a) = key("param") {
                LevelRecord::Param(index(a)?)
            } else if let Some(a) = key("max") {
                let (x, y) = pair(a)?;
                LevelRecord::Max(x, y)
            } else if let Some(a) = key("imax") {
                let (x, y) = pair(a)?;
                LevelRecord::IMax(x, y)
            } else {
                return Err("unknown universe constructor".into());
            };
            Ok(Record::Level(id, level))
        }
        _ => Ok(Record::Expr(id, expression(v)?)),
    }
}

fn expression(v: json::Value<'_>) -> Result<ExprRecord> {
    let binder = |a: json::Value<'_>, lambda: bool| -> Result<ExprRecord> {
        let a = exactly(a, &["name", "type", "body", "binderInfo"])?;
        let info = a.field("binderInfo")?.as_str()?;
        if !matches!(
            &*info,
            "default" | "implicit" | "strictImplicit" | "instImplicit"
        ) {
            return Err("unknown binder info".into());
        }
        Ok(ExprRecord::Binder(
            index_field(a, "name")?,
            lambda,
            index_field(a, "type")?,
            index_field(a, "body")?,
        ))
    };
    Ok(if let Some(a) = v.get("bvar") {
        ExprRecord::BVar(u32::try_from(a.as_u64()?).map_err(|_| "bound variable too large")?)
    } else if let Some(a) = v.get("sort") {
        ExprRecord::Sort(index(a)?)
    } else if let Some(a) = v.get("const") {
        let a = exactly(a, &["name", "us"])?;
        let mut us = Vec::new();
        for level in a.field("us")?.elements()? {
            us.push(index(level)?);
        }
        ExprRecord::Const(index_field(a, "name")?, us.into())
    } else if let Some(a) = v.get("app") {
        let a = exactly(a, &["fn", "arg"])?;
        ExprRecord::App(index_field(a, "fn")?, index_field(a, "arg")?)
    } else if let Some(a) = v.get("lam") {
        binder(a, true)?
    } else if let Some(a) = v.get("forallE") {
        binder(a, false)?
    } else if let Some(a) = v.get("letE") {
        let a = exactly(a, &["name", "type", "value", "body", "nondep"])?;
        a.field("nondep")?.as_bool()?;
        ExprRecord::Let(
            index_field(a, "name")?,
            index_field(a, "type")?,
            index_field(a, "value")?,
            index_field(a, "body")?,
        )
    } else if let Some(a) = v.get("proj") {
        let a = exactly(a, &["typeName", "idx", "struct"])?;
        let idx = u32::try_from(a.field("idx")?.as_u64()?)
            .map_err(|_| "projection index exceeds 32 bits")?;
        ExprRecord::Proj(index_field(a, "typeName")?, idx, index_field(a, "struct")?)
    } else if let Some(a) = v.get("natVal") {
        let s = a.as_str()?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid Nat literal".into());
        }
        ExprRecord::Nat(s.parse().map_err(|_| "invalid Nat literal")?)
    } else if let Some(a) = v.get("strVal") {
        ExprRecord::Str(a.as_str()?.into())
    } else if let Some(a) = v.get("mdata") {
        let a = exactly(a, &["expr", "data"])?;
        ExprRecord::MData(index_field(a, "expr")?)
    } else {
        return Err("unknown expression constructor".into());
    })
}

/// A cursor over the bytes of a line in exactly the layout lean4export
/// writes. It recognizes only plain JSON (no whitespace, escapes or unusual
/// numbers); anything else goes to the general reader.
pub(crate) struct Exact<'a> {
    rest: &'a [u8],
}

impl<'a> Exact<'a> {
    #[inline(always)]
    pub(crate) fn new(rest: &'a [u8]) -> Self {
        Self { rest }
    }
    #[inline(always)]
    pub(crate) fn remaining(&self) -> &'a [u8] {
        self.rest
    }
    #[inline(always)]
    pub(crate) fn literal(&mut self, s: &[u8]) -> Option<()> {
        self.rest = self.rest.strip_prefix(s)?;
        Some(())
    }
    /// A natural number of at most 19 digits, without leading zeros.
    #[inline(always)]
    pub(crate) fn natural(&mut self) -> Option<u64> {
        let s = self.rest;
        if let Some(bytes) = s.get(..8) {
            let w0 = u64::from_le_bytes(bytes.try_into().unwrap()).wrapping_sub(ZEROS);
            let r0 = digit_run(w0);
            if r0 == 0 {
                return None;
            }
            if r0 > 1 && (w0 as u8) == 0 {
                return None;
            }
            if r0 < 8 {
                let n = digits_value(w0, r0);
                self.rest = &s[r0..];
                return Some(n);
            }
            // r0 == 8: most large export indices are 8 or 9 digits.
            let v0 = digits_value_8(w0);
            if let Some(&b8) = s.get(8) {
                let d8 = b8.wrapping_sub(b'0');
                if d8 > 9 {
                    self.rest = &s[8..];
                    return Some(v0);
                }
                if let Some(&b9) = s.get(9) {
                    let d9 = b9.wrapping_sub(b'0');
                    if d9 > 9 {
                        self.rest = &s[9..];
                        return Some(v0 * 10 + u64::from(d8));
                    }
                }
            }
        }
        self.natural_cold()
    }
    #[cold]
    #[inline(never)]
    fn natural_cold(&mut self) -> Option<u64> {
        let s = self.rest;
        let (n, len) = bytewise_natural(s)?;
        if len > 1 && s[0] == b'0' {
            return None;
        }
        self.rest = &s[len..];
        Some(n)
    }
    /// A string without escapes or control characters.
    pub(crate) fn plain_string(&mut self) -> Option<&'a str> {
        self.literal(b"\"")?;
        let end = plain_end(self.rest, 0)?;
        let s = std::str::from_utf8(&self.rest[..end]).ok()?;
        self.rest = &self.rest[end + 1..];
        Some(s)
    }
    #[inline(always)]
    pub(crate) fn peek(&self, offset: usize) -> Option<u8> {
        self.rest.get(offset).copied()
    }
    #[inline]
    pub(crate) fn binder_info(&mut self) -> Option<()> {
        let lit: &[u8] = match self.peek(1)? {
            b'd' => b"\"default\"",
            b's' => b"\"strictImplicit\"",
            b'i' => match self.peek(2)? {
                b'm' => b"\"implicit\"",
                b'n' => b"\"instImplicit\"",
                _ => return None,
            },
            _ => return None,
        };
        self.literal(lit)
    }
    /// The end of the line, if the cursor is there: the length of the line
    /// relative to `start_len` (the byte length at `Exact::new`).
    #[inline(always)]
    pub(crate) fn line_end(&self, start_len: usize) -> Option<usize> {
        match self.rest.first() {
            None | Some(b'\n') => Some(start_len - self.rest.len()),
            Some(_) => None,
        }
    }
    /// A natural number fitting in `u32`, without leading zeros.
    #[inline(always)]
    pub(crate) fn natural_u32(&mut self) -> Option<u32> {
        u32::try_from(self.natural()?).ok()
    }
    /// Advance past a trailing `\n` (`Some(true)`), or accept end-of-block (`Some(false)`).
    #[inline(always)]
    pub(crate) fn end_of_line(&mut self) -> Option<bool> {
        match self.rest.first() {
            Some(b'\n') => {
                self.rest = &self.rest[1..];
                Some(true)
            }
            None => Some(false),
            Some(_) => None,
        }
    }
}

/// The index of the closing quote of a string without escapes or control
/// characters that starts at `at`.
#[inline]
fn plain_end(bytes: &[u8], mut at: usize) -> Option<usize> {
    while let Some(&b) = bytes.get(at) {
        match b {
            b'"' => return Some(at),
            b'\\' | 0..0x20 => return None,
            _ => at += 1,
        }
    }
    None
}

/// The leading run of 1 to 19 digits of `s`, read a byte at a time: its
/// value and length.
#[cold]
fn bytewise_natural(s: &[u8]) -> Option<(u64, usize)> {
    let (mut n, mut len) = (0u64, 0);
    for &b in s.iter().take(20) {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            break;
        }
        // Nineteen digits stay below 2^64.
        n = n.wrapping_mul(10).wrapping_add(u64::from(d));
        len += 1;
    }
    (1..=19).contains(&len).then_some((n, len))
}

const ZEROS: u64 = 0x3030_3030_3030_3030;

/// The number of leading decimal digits in the eight bytes `w - ZEROS`.
/// A byte below `'0'` borrows from the bytes after it, which only matters
/// past the first non-digit.
#[inline(always)]
fn digit_run(w: u64) -> usize {
    let non_digit = (w.wrapping_add(0x7676_7676_7676_7676) | w) & 0x8080_8080_8080_8080;
    (non_digit.trailing_zeros() / 8) as usize
}

/// The value of all 8 decimal digits in `w - ZEROS`.
#[inline(always)]
fn digits_value_8(w: u64) -> u64 {
    let pairs = w.wrapping_mul(10).wrapping_add(w >> 8);
    let low = (pairs & 0x0000_00FF_0000_00FF).wrapping_mul(100 + (1_000_000 << 32));
    let high = ((pairs >> 16) & 0x0000_00FF_0000_00FF).wrapping_mul(1 + (10_000 << 32));
    low.wrapping_add(high) >> 32
}

/// The value of the first `run` (1 to 7) digits of `w - ZEROS`: shifted to
/// the top, the digits are combined pairwise, then the pairs in two
/// multiplications.
#[inline(always)]
fn digits_value(w: u64, run: usize) -> u64 {
    digits_value_8(w << (64 - 8 * run))
}

const BLOCK_BYTES: usize = 4 << 20;
const PAR_BLOCK_BYTES: usize = 1 << 20;

/// Pre-parsed fast-path export line produced by parallel block parser workers.
/// Every index fits in `u32`; anything outside the exact fast layout (including
/// line 1 metadata, declarations, `letE`, `il`, `>=3` universe args, large indices,
/// or syntax errors) is emitted as `Raw { start, end }` for the commit thread.
#[derive(Clone, Copy)]
pub(crate) enum FastOp {
    App { id: u32, f: u32, a: u32 },
    Pi { id: u32, name: u32, d: u32, b: u32 },
    Lam { id: u32, name: u32, d: u32, b: u32 },
    NameStr { id: u32, pre: u32, start: u32, end: u32 },
    Const0 { id: u32, name: u32 },
    Const1 { id: u32, name: u32, u0: u32 },
    Const2 { id: u32, name: u32, u0: u32, u1: u32 },
    Proj { id: u32, name: u32, idx: u32, s: u32 },
    BVar { id: u32, idx: u32 },
    Sort { id: u32, level: u32 },
    Raw { start: u32, end: u32 },
}

#[inline(always)]
fn parse_binder_raw(c: &mut Exact<'_>) -> Option<(u32, u32, u32)> {
    c.literal(b",\"body\":")?;
    let b = c.natural_u32()?;
    c.literal(b",\"name\":")?;
    let name = c.natural_u32()?;
    c.literal(b",\"type\":")?;
    let d = c.natural_u32()?;
    c.literal(b"}")?;
    Some((name, d, b))
}

#[inline(always)]
fn parse_fast_line(bytes: &[u8], base_len: usize) -> Option<(FastOp, &[u8], bool)> {
    let mut c = Exact::new(bytes);
    match c.peek(2)? {
        b'a' => {
            c.literal(b"{\"app\":{\"arg\":")?;
            let a = c.natural_u32()?;
            c.literal(b",\"fn\":")?;
            let f = c.natural_u32()?;
            c.literal(b"},\"ie\":")?;
            let id = c.natural_u32()?;
            c.literal(b"}")?;
            let more = c.end_of_line()?;
            Some((FastOp::App { id, f, a }, c.remaining(), more))
        }
        b'f' => {
            c.literal(b"{\"forallE\":{\"binderInfo\":")?;
            c.binder_info()?;
            let (name, d, b) = parse_binder_raw(&mut c)?;
            c.literal(b",\"ie\":")?;
            let id = c.natural_u32()?;
            c.literal(b"}")?;
            let more = c.end_of_line()?;
            Some((FastOp::Pi { id, name, d, b }, c.remaining(), more))
        }
        b'i' => match c.peek(3)? {
            b'e' => {
                c.literal(b"{\"ie\":")?;
                let id = c.natural_u32()?;
                match c.peek(2)? {
                    b'l' if c.peek(3) == Some(b'a') => {
                        c.literal(b",\"lam\":{\"binderInfo\":")?;
                        c.binder_info()?;
                        let (name, d, b) = parse_binder_raw(&mut c)?;
                        c.literal(b"}")?;
                        let more = c.end_of_line()?;
                        Some((FastOp::Lam { id, name, d, b }, c.remaining(), more))
                    }
                    b'p' => {
                        c.literal(b",\"proj\":{\"idx\":")?;
                        let idx = c.natural_u32()?;
                        c.literal(b",\"struct\":")?;
                        let s = c.natural_u32()?;
                        c.literal(b",\"typeName\":")?;
                        let name = c.natural_u32()?;
                        c.literal(b"}}")?;
                        let more = c.end_of_line()?;
                        Some((FastOp::Proj { id, name, idx, s }, c.remaining(), more))
                    }
                    b's' if c.peek(3) == Some(b'o') => {
                        c.literal(b",\"sort\":")?;
                        let level = c.natural_u32()?;
                        c.literal(b"}")?;
                        let more = c.end_of_line()?;
                        Some((FastOp::Sort { id, level }, c.remaining(), more))
                    }
                    _ => None,
                }
            }
            b'n' => {
                c.literal(b"{\"in\":")?;
                let id = c.natural_u32()?;
                c.literal(b",\"str\":{\"pre\":")?;
                let pre = c.natural_u32()?;
                c.literal(b",\"str\":")?;
                let before_len = c.remaining().len();
                let part = c.plain_string()?;
                c.literal(b"}}")?;
                let more = c.end_of_line()?;
                let start = (base_len - before_len + 1) as u32;
                let end = start + part.len() as u32;
                Some((FastOp::NameStr { id, pre, start, end }, c.remaining(), more))
            }
            _ => None,
        },
        b'c' => {
            c.literal(b"{\"const\":{\"name\":")?;
            let name = c.natural_u32()?;
            c.literal(b",\"us\":[")?;
            if c.literal(b"]").is_some() {
                c.literal(b"},\"ie\":")?;
                let id = c.natural_u32()?;
                c.literal(b"}")?;
                let more = c.end_of_line()?;
                return Some((FastOp::Const0 { id, name }, c.remaining(), more));
            }
            let u0 = c.natural_u32()?;
            if c.literal(b"]").is_some() {
                c.literal(b"},\"ie\":")?;
                let id = c.natural_u32()?;
                c.literal(b"}")?;
                let more = c.end_of_line()?;
                return Some((FastOp::Const1 { id, name, u0 }, c.remaining(), more));
            }
            c.literal(b",")?;
            let u1 = c.natural_u32()?;
            c.literal(b"]},\"ie\":")?;
            let id = c.natural_u32()?;
            c.literal(b"}")?;
            let more = c.end_of_line()?;
            Some((FastOp::Const2 { id, name, u0, u1 }, c.remaining(), more))
        }
        b'b' => {
            c.literal(b"{\"bvar\":")?;
            let idx = c.natural_u32()?;
            c.literal(b",\"ie\":")?;
            let id = c.natural_u32()?;
            c.literal(b"}")?;
            let more = c.end_of_line()?;
            Some((FastOp::BVar { id, idx }, c.remaining(), more))
        }
        _ => None,
    }
}

/// Parse all lines in a stripped block into `ops`. If `bytes` exceeds `u32::MAX` bytes,
/// returns `false` so the caller falls back to direct byte-block scanning.
fn parse_block(bytes: &[u8], first_block: bool, ops: &mut Vec<FastOp>) -> bool {
    ops.clear();
    if bytes.len() > u32::MAX as usize {
        return false;
    }
    let base_len = bytes.len();
    let mut rest = bytes;
    if first_block {
        let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
        ops.push(FastOp::Raw { start: 0, end: len as u32 });
        if len >= rest.len() {
            return true;
        }
        rest = &rest[len + 1..];
    }
    loop {
        if let Some((op, next, more)) = parse_fast_line(rest, base_len) {
            ops.push(op);
            if !more {
                return true;
            }
            rest = next;
        } else {
            let start = (base_len - rest.len()) as u32;
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            ops.push(FastOp::Raw { start, end: start + len as u32 });
            if len >= rest.len() {
                return true;
            }
            rest = &rest[len + 1..];
        }
    }
}

/// Read `input` on a reader thread, pre-parse `PAR_BLOCK_BYTES` line-aligned blocks in
/// parallel across `parsers` worker threads in round-robin FIFO order, and deliver each
/// `(bytes, ops)` pair to `consume` in exact input order.
pub(crate) fn parsed_blocks(
    input: impl Read + Send,
    parsers: usize,
    mut consume: impl FnMut(&[u8], Option<&[FastOp]>) -> Result<()>,
) -> Result<()> {
    let parsers = parsers.max(1);
    let (spent_tx, spent_rx) = mpsc::channel::<Vec<u8>>();
    let mut raw_txs = Vec::with_capacity(parsers);
    let mut raw_rxs = Vec::with_capacity(parsers);
    let mut done_txs = Vec::with_capacity(parsers);
    let mut done_rxs = Vec::with_capacity(parsers);
    let mut ops_spent_txs = Vec::with_capacity(parsers);
    let mut ops_spent_rxs = Vec::with_capacity(parsers);
    for _ in 0..parsers {
        let (rtx, rrx) = mpsc::sync_channel::<(Vec<u8>, bool)>(2);
        let (dtx, drx) = mpsc::sync_channel::<(Vec<u8>, Vec<FastOp>, bool)>(2);
        let (otx, orx) = mpsc::channel::<Vec<FastOp>>();
        raw_txs.push(rtx);
        raw_rxs.push(rrx);
        done_txs.push(dtx);
        done_rxs.push(drx);
        ops_spent_txs.push(otx);
        ops_spent_rxs.push(orx);
    }
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_blocks_rr(input, raw_txs, spent_rx))
            .map_err(|e| e.to_string())?;
        let mut workers = Vec::with_capacity(parsers);
        for (idx, ((rrx, dtx), orx)) in raw_rxs
            .into_iter()
            .zip(done_txs.into_iter())
            .zip(ops_spent_rxs.into_iter())
            .enumerate()
        {
            let handle = std::thread::Builder::new()
                .name(format!("parse-{idx}"))
                .spawn_scoped(scope, move || {
                    for (block, first_block) in rrx {
                        let bytes = block.strip_suffix(b"\n").unwrap_or(&block);
                        let mut ops = orx.try_recv().unwrap_or_else(|_| Vec::with_capacity(20_000));
                        let ok = parse_block(bytes, first_block, &mut ops);
                        if dtx.send((block, ops, ok)).is_err() {
                            return;
                        }
                    }
                })
                .map_err(|e| e.to_string())?;
            workers.push(handle);
        }
        let result = (|| {
            let mut slot = 0usize;
            while let Ok((block, ops, ok)) = done_rxs[slot].recv() {
                let bytes = block.strip_suffix(b"\n").unwrap_or(&block);
                consume(bytes, ok.then_some(ops.as_slice()))?;
                let _ = spent_tx.send(block);
                let _ = ops_spent_txs[slot].send(ops);
                slot += 1;
                if slot == parsers {
                    slot = 0;
                }
            }
            Ok(())
        })();
        // Drop all downstream receivers first so workers and reader unblock immediately on error.
        drop(done_rxs);
        drop(ops_spent_txs);
        drop(spent_tx);
        let mut worker_panic = false;
        for w in workers {
            if w.join().is_err() {
                worker_panic = true;
            }
        }
        let read = reader
            .join()
            .unwrap_or_else(|_| Err("input reader panicked".into()));
        let combined = result.and(read);
        if worker_panic && combined.is_ok() {
            return Err("input parser panicked".into());
        }
        combined
    })
}

fn read_blocks_rr(
    mut input: impl Read,
    slots: Vec<mpsc::SyncSender<(Vec<u8>, bool)>>,
    spent: mpsc::Receiver<Vec<u8>>,
) -> Result<()> {
    let mut block = Vec::new();
    let mut filled = 0;
    let mut slot = 0usize;
    let mut first = true;
    loop {
        if block.len() == filled {
            block.resize(filled + PAR_BLOCK_BYTES, 0);
        }
        let n = input
            .read(&mut block[filled..])
            .map_err(|e| e.to_string())?;
        if n == 0 {
            block.truncate(filled);
            if !block.is_empty() {
                let _ = slots[slot].send((block, first));
            }
            return Ok(());
        }
        let start = filled;
        filled += n;
        if filled >= PAR_BLOCK_BYTES
            && let Some(last) = memchr::memrchr(b'\n', &block[start..filled])
        {
            let cut = start + last + 1;
            let mut next = spent.try_recv().unwrap_or_default();
            let carry = filled - cut;
            if next.len() < carry {
                next.resize(carry, 0);
            }
            next[..carry].copy_from_slice(&block[cut..filled]);
            filled = carry;
            block.truncate(cut);
            let is_first = first;
            first = false;
            if slots[slot].send((std::mem::replace(&mut block, next), is_first)).is_err() {
                return Ok(());
            }
            slot += 1;
            if slot == slots.len() {
                slot = 0;
            }
        }
    }
}

/// Read `input` on a separate thread and pass each line-aligned block
/// (stripped of its trailing newline, if any) to `consume` in order. Stops
/// at the first error, from reading or from `consume`.
pub(crate) fn blocks(
    input: impl Read + Send,
    mut consume: impl FnMut(&[u8]) -> Result<()>,
) -> Result<()> {
    let (block_tx, block_rx) = mpsc::sync_channel::<Vec<u8>>(2);
    let (spent_tx, spent_rx) = mpsc::channel::<Vec<u8>>();
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_blocks(input, block_tx, spent_rx))
            .map_err(|e| e.to_string())?;
        let result = (|| {
            for block in &block_rx {
                let bytes = block.strip_suffix(b"\n").unwrap_or(&block);
                consume(bytes)?;
                let _ = spent_tx.send(block);
            }
            Ok(())
        })();
        drop(block_rx);
        let read = reader
            .join()
            .unwrap_or_else(|_| Err("input reader panicked".into()));
        result.and(read)
    })
}

/// Read `input` on a separate thread and pass its lines to `consume` in
/// order, each with its number. `consume` gets the input from the start of
/// a line to the end of its block and returns the length of the line. Stops
/// at the first error, from reading or from `consume`.
#[cfg(test)]
pub(crate) fn lines(
    input: impl Read + Send,
    mut consume: impl FnMut(u64, &[u8]) -> Result<usize>,
) -> Result<()> {
    let mut line_no = 0;
    blocks(input, |bytes| {
        let mut start = 0;
        loop {
            line_no += 1;
            start += consume(line_no, &bytes[start..])?;
            if start >= bytes.len() {
                break;
            }
            start += 1;
        }
        Ok(())
    })
}

/// Send `input` in blocks of whole lines; the input's last line need not
/// end with a newline. Blocks come back through `spent` for reuse.
fn read_blocks(
    mut input: impl Read,
    blocks: mpsc::SyncSender<Vec<u8>>,
    spent: mpsc::Receiver<Vec<u8>>,
) -> Result<()> {
    let mut block = Vec::new();
    let mut filled = 0;
    loop {
        if block.len() == filled {
            block.resize(filled + BLOCK_BYTES, 0);
        }
        let n = input
            .read(&mut block[filled..])
            .map_err(|e| e.to_string())?;
        if n == 0 {
            block.truncate(filled);
            if !block.is_empty() {
                let _ = blocks.send(block);
            }
            return Ok(());
        }
        let start = filled;
        filled += n;
        // A line longer than a block keeps the block growing until it ends.
        if filled >= BLOCK_BYTES
            && let Some(last) = memchr::memrchr(b'\n', &block[start..filled])
        {
            let cut = start + last + 1;
            // A returned block keeps its length, so only its growth is zeroed.
            let mut next = spent.try_recv().unwrap_or_default();
            let carry = filled - cut;
            if next.len() < carry {
                next.resize(carry, 0);
            }
            next[..carry].copy_from_slice(&block[cut..filled]);
            filled = carry;
            block.truncate(cut);
            if blocks.send(std::mem::replace(&mut block, next)).is_err() {
                return Ok(());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn naturals_read_as_decimal() {
        for text in ["0", "7", "10", "1234567", "12345678", "123456789", "1234567890", "999999999999999", "1000000000000000", "18446744073709551615", "9999999999999999999"] {
            for tail in ["", "}", ",\"fn\":12345678}", "]}"] {
                let line = format!("{text}{tail}");
                let mut c = Exact::new(line.as_bytes());
                let expected = text.parse::<u64>().ok().filter(|_| text.len() <= 19);
                assert_eq!(c.natural(), expected, "{line}");
                if expected.is_some() {
                    assert_eq!(line.len() - c.remaining().len(), text.len());
                }
            }
        }
        for text in ["", "01", "00", "01234567", "012345678", "x1", "20000000000000000000"] {
            assert_eq!(Exact::new(format!("{text}}}").as_bytes()).natural(), None, "{text}");
        }
    }

    /// A reader returning at most `sizes[k % sizes.len()]` bytes on its `k`th read.
    struct ShortReads<'a> {
        data: &'a [u8],
        sizes: &'a [usize],
        reads: usize,
    }

    impl Read for ShortReads<'_> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            let n = self.sizes[self.reads % self.sizes.len()]
                .min(buf.len())
                .min(self.data.len());
            buf[..n].copy_from_slice(&self.data[..n]);
            self.data = &self.data[n..];
            self.reads += 1;
            Ok(n)
        }
    }

    /// The input's lines as (number, start, length): separated by newlines, numbered from 1, the
    /// last one ending at the end of the input or at a final newline.
    fn expected(input: &[u8]) -> Vec<(u64, usize, usize)> {
        let mut lines = Vec::new();
        let mut start = 0;
        while start < input.len() {
            let len = memchr::memchr(b'\n', &input[start..]).unwrap_or(input.len() - start);
            lines.push((lines.len() as u64 + 1, start, len));
            start += len + 1;
        }
        lines
    }

    /// The lines `lines` hands over for `input` read through `reader`, checking that each gets
    /// the input from the start of its line up to a newline at or after its end, or to the end
    /// of the input. The input up to the end of a block is compared once per block.
    fn received(input: &[u8], reader: impl Read + Send) -> Vec<(u64, usize, usize)> {
        let mut lines_seen = Vec::new();
        let (mut at, mut block_end) = (0, 0);
        lines(reader, |line_no, rest| {
            let end = at + rest.len();
            assert!(
                matches!(input.get(end), None | Some(b'\n')),
                "line {line_no} gets a block that does not end at a line end"
            );
            if end != block_end {
                assert_eq!(&input[at..end], rest, "line {line_no} does not get its input");
                block_end = end;
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            assert_eq!(&input[at..at + len], &rest[..len], "line {line_no} does not get its input");
            lines_seen.push((line_no, at, len));
            at += len + 1;
            Ok(len)
        })
        .unwrap();
        lines_seen
    }

    /// Lines of the given lengths, separated by newlines.
    fn input_of(lengths: &[usize], final_newline: bool) -> Vec<u8> {
        let mut input = Vec::new();
        for (i, &len) in lengths.iter().enumerate() {
            input.extend(std::iter::repeat_n(b'a' + (i % 26) as u8, len));
            if final_newline || i + 1 < lengths.len() {
                input.push(b'\n');
            }
        }
        input
    }

    /// Check `lines` on `input`, read whole and in short reads of each of `sizes` in turn.
    fn check_lines(input: &[u8], sizes: &[usize]) {
        let lines = expected(input);
        assert_eq!(received(input, input), lines);
        let reader = ShortReads { data: input, sizes, reads: 0 };
        assert_eq!(received(input, reader), lines);
    }

    const SIZES: [usize; 7] = [1, 2, 3, 4093, 1 << 16, BLOCK_BYTES - 1, BLOCK_BYTES + 5];

    #[test]
    fn lines_straddling_block_boundaries_arrive_once_in_order() {
        let mut lengths = Vec::new();
        let (mut total, mut state) = (0, 0x9e37_79b9_7f4a_7c15u64);
        while total < 3 * BLOCK_BYTES + 1000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let len = (state % 3000) as usize;
            lengths.push(len);
            total += len + 1;
        }
        check_lines(&input_of(&lengths, true), &SIZES);
        check_lines(&input_of(&lengths, false), &SIZES);
        // The first line's newline at either side of the first block's end.
        for first in BLOCK_BYTES - 3..BLOCK_BYTES + 2 {
            for final_newline in [true, false] {
                check_lines(&input_of(&[first, 0, 5, 7], final_newline), &SIZES);
            }
        }
    }

    #[test]
    fn lines_longer_than_a_block_arrive_whole() {
        let lengths = [5, 2 * BLOCK_BYTES + 17, 0, 3, BLOCK_BYTES * 3 / 2, 1];
        check_lines(&input_of(&lengths, true), &SIZES);
        check_lines(&input_of(&lengths, false), &SIZES);
        check_lines(&input_of(&[3 * BLOCK_BYTES], false), &SIZES);
    }

    #[test]
    fn the_final_newline_may_be_missing() {
        for input in [&b"a"[..], b"a\nbc", b"\na", b"a\n\nb"] {
            check_lines(input, &[1]);
        }
        check_lines(&input_of(&[10, BLOCK_BYTES, 3], false), &SIZES);
    }

    #[test]
    fn empty_lines_arrive_as_lines() {
        for input in [&b""[..], b"\n", b"\n\n", b"a\n\n\nb\n\n"] {
            check_lines(input, &[1]);
        }
        check_lines(&vec![b'\n'; BLOCK_BYTES + 10], &[1 << 16, BLOCK_BYTES - 1]);
    }

    #[test]
    fn single_byte_reads_across_a_block_boundary() {
        check_lines(&input_of(&[BLOCK_BYTES - 10, 4, 30, 0, 2], false), &[1]);
    }

    #[test]
    fn reading_stops_at_the_first_error() {
        let input = input_of(&[1; 10], true);
        let mut calls = 0;
        let result = lines(&input[..], |line_no, rest| {
            calls += 1;
            if line_no == 3 {
                return Err("rejected".into());
            }
            Ok(memchr::memchr(b'\n', rest).unwrap_or(rest.len()))
        });
        assert!(result.is_err());
        assert_eq!(calls, 3);
        struct Failing;
        impl Read for Failing {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("unreadable"))
            }
        }
        assert!(lines(Failing, |_, _| Ok(0)).is_err());
    }
}
