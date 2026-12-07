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
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Exact<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }
    #[inline]
    pub(crate) fn literal(&mut self, s: &[u8]) -> Option<()> {
        let end = self.at + s.len();
        (self.bytes.get(self.at..end)? == s).then(|| self.at = end)
    }
    /// A natural number of at most 19 digits, without leading zeros.
    #[inline(always)]
    pub(crate) fn natural(&mut self) -> Option<u64> {
        let rest = &self.bytes[self.at..];
        let (n, len) = match swar_natural(rest) {
            Some((_, 0)) => return None,
            Some(parsed) => parsed,
            None => bytewise_natural(rest)?,
        };
        if len > 1 && rest[0] == b'0' {
            return None;
        }
        self.at += len;
        Some(n)
    }
    /// A string without escapes or control characters.
    pub(crate) fn plain_string(&mut self) -> Option<&'a str> {
        self.literal(b"\"")?;
        let start = self.at;
        let end = plain_end(self.bytes, start)?;
        let s = std::str::from_utf8(&self.bytes[start..end]).ok()?;
        self.at = end + 1;
        Some(s)
    }
    #[inline(always)]
    pub(crate) fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.at + offset).copied()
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
    /// The end of the line, if the cursor is there: the length of the line.
    pub(crate) fn line_end(&self) -> Option<usize> {
        match self.bytes.get(self.at) {
            None | Some(b'\n') => Some(self.at),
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

const POWERS_OF_TEN: [u64; 8] = [1, 10, 100, 1_000, 10_000, 100_000, 1_000_000, 10_000_000];

/// The number of leading decimal digits in the eight bytes `w - ZEROS`.
/// A byte below `'0'` borrows from the bytes after it, which only matters
/// past the first non-digit.
#[inline(always)]
fn digit_run(w: u64) -> usize {
    let non_digit = (w.wrapping_add(0x7676_7676_7676_7676) | w) & 0x8080_8080_8080_8080;
    (non_digit.trailing_zeros() / 8) as usize
}

/// The value of the first `run` (1 to 8) digits of `w - ZEROS`: shifted to
/// the top, the digits are combined pairwise, then the pairs in two
/// multiplications.
#[inline(always)]
fn digits_value(w: u64, run: usize) -> u64 {
    let v = w << (64 - 8 * run);
    let pairs = v.wrapping_mul(10).wrapping_add(v >> 8);
    let low = (pairs & 0x0000_00FF_0000_00FF).wrapping_mul(100 + (1_000_000 << 32));
    let high = ((pairs >> 16) & 0x0000_00FF_0000_00FF).wrapping_mul(1 + (10_000 << 32));
    low.wrapping_add(high) >> 32
}

/// A run of at most 15 leading digits read eight bytes at a time, if `s`
/// has the bytes for it: its value and length.
#[inline(always)]
fn swar_natural(s: &[u8]) -> Option<(u64, usize)> {
    let word = |i: usize| -> Option<u64> {
        let bytes = s.get(i..i + 8)?;
        Some(u64::from_le_bytes(bytes.try_into().ok()?).wrapping_sub(ZEROS))
    };
    let w0 = word(0)?;
    let r0 = digit_run(w0);
    if r0 < 8 {
        return Some((if r0 == 0 { 0 } else { digits_value(w0, r0) }, r0));
    }
    let w1 = word(8)?;
    let r1 = digit_run(w1);
    match r1 {
        0 => Some((digits_value(w0, 8), 8)),
        8 => None,
        _ => Some((
            digits_value(w0, 8) * POWERS_OF_TEN[r1] + digits_value(w1, r1),
            8 + r1,
        )),
    }
}

const BLOCK_BYTES: usize = 2 << 20;

pub(crate) const OP_ID_MASK: u32 = 0x0FFF_FFFF;
pub(crate) const TAG_APP: u32 = 0;
pub(crate) const TAG_PI: u32 = 1;
pub(crate) const TAG_LAM: u32 = 2;
pub(crate) const TAG_CONST: u32 = 3;
pub(crate) const TAG_NAME_STR: u32 = 4;
pub(crate) const TAG_NAME_NUM: u32 = 5;
pub(crate) const TAG_PROJ: u32 = 6;
pub(crate) const TAG_BVAR: u32 = 7;
pub(crate) const TAG_SORT: u32 = 8;
pub(crate) const TAG_LEVEL_SUCC: u32 = 9;
pub(crate) const TAG_LEVEL_PARAM: u32 = 10;
pub(crate) const TAG_LEVEL_MAX: u32 = 11;
pub(crate) const TAG_LEVEL_IMAX: u32 = 12;
pub(crate) const TAG_RAW: u32 = 13;

/// Compact 16-byte pre-parsed fast-path export op produced off the commit thread.
/// Top 4 bits of `w0` hold the `TAG_*` opcode; low 28 bits of `w0` hold the dense index
/// (0 for `TAG_RAW`, where `w1 = start` and `w2 = len`). Unusual layouts, declarations, and
/// lines with >28-bit indices fall back to `TAG_RAW` for exact handling on the commit thread.
#[derive(Clone, Copy)]
pub(crate) struct FastOp {
    pub(crate) w0: u32,
    pub(crate) w1: u32,
    pub(crate) w2: u32,
    pub(crate) w3: u32,
}

impl FastOp {
    #[inline(always)]
    fn pack(tag: u32, id: u32, w1: u32, w2: u32, w3: u32) -> Self {
        Self { w0: (tag << 28) | id, w1, w2, w3 }
    }
    #[inline(always)]
    fn raw(start: u32, len: u32) -> Self {
        Self { w0: TAG_RAW << 28, w1: start, w2: len, w3: 0 }
    }
}

pub(crate) struct ParsedBlock {
    pub(crate) raw: Vec<u8>,
    pub(crate) ops: Vec<FastOp>,
    pub(crate) levels: Vec<u32>,
}

/// Byte slice of the `target`-th newline-delimited line inside `raw` (cold fallback path).
#[cold]
pub(crate) fn raw_line_at(raw: &[u8], target: usize) -> &[u8] {
    let bytes = raw.strip_suffix(b"\n").unwrap_or(raw);
    let mut start = 0usize;
    let mut idx = 0usize;
    loop {
        let len = memchr::memchr(b'\n', &bytes[start..]).unwrap_or(bytes.len() - start);
        if idx == target {
            return &bytes[start..start + len];
        }
        start += len + 1;
        idx += 1;
    }
}

#[inline(always)]
fn u32_nat(c: &mut Exact<'_>) -> Option<u32> {
    let n = c.natural()?;
    (n <= u64::from(u32::MAX)).then_some(n as u32)
}

#[inline(always)]
fn u28_id(c: &mut Exact<'_>) -> Option<u32> {
    let n = c.natural()?;
    (n <= u64::from(OP_ID_MASK)).then_some(n as u32)
}

#[inline(always)]
fn binder_fields_raw(c: &mut Exact<'_>) -> Option<(u32, u32, u32)> {
    c.literal(b",\"body\":")?;
    let b = u32_nat(c)?;
    c.literal(b",\"name\":")?;
    let name = u32_nat(c)?;
    c.literal(b",\"type\":")?;
    let d = u32_nat(c)?;
    c.literal(b"}")?;
    Some((d, b, name))
}

#[inline(always)]
fn parse_fast_op(rest: &[u8], line_offset: usize, levels: &mut Vec<u32>) -> Option<(FastOp, usize)> {
    let mut c = Exact::new(rest);
    match *rest.get(2)? {
        b'a' => {
            c.literal(b"{\"app\":{\"arg\":")?;
            let a = u32_nat(&mut c)?;
            c.literal(b",\"fn\":")?;
            let f = u32_nat(&mut c)?;
            c.literal(b"},\"ie\":")?;
            let id = u28_id(&mut c)?;
            c.literal(b"}")?;
            let len = c.line_end()?;
            Some((FastOp::pack(TAG_APP, id, f, a, 0), len))
        }
        b'f' => {
            c.literal(b"{\"forallE\":{\"binderInfo\":")?;
            c.binder_info()?;
            let (d, b, name) = binder_fields_raw(&mut c)?;
            c.literal(b",\"ie\":")?;
            let id = u28_id(&mut c)?;
            c.literal(b"}")?;
            let len = c.line_end()?;
            Some((FastOp::pack(TAG_PI, id, d, b, name), len))
        }
        b'i' if rest.get(3) == Some(&b'e') => {
            c.literal(b"{\"ie\":")?;
            let id = u28_id(&mut c)?;
            match c.peek(2)? {
                b'l' if c.peek(3) == Some(b'a') => {
                    c.literal(b",\"lam\":{\"binderInfo\":")?;
                    c.binder_info()?;
                    let (d, b, name) = binder_fields_raw(&mut c)?;
                    c.literal(b"}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_LAM, id, d, b, name), len))
                }
                b'p' => {
                    c.literal(b",\"proj\":{\"idx\":")?;
                    let idx = u32_nat(&mut c)?;
                    c.literal(b",\"struct\":")?;
                    let s = u32_nat(&mut c)?;
                    c.literal(b",\"typeName\":")?;
                    let n = u32_nat(&mut c)?;
                    c.literal(b"}}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_PROJ, id, n, idx, s), len))
                }
                b's' if c.peek(3) == Some(b'o') => {
                    c.literal(b",\"sort\":")?;
                    let l = u32_nat(&mut c)?;
                    c.literal(b"}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_SORT, id, l, 0, 0), len))
                }
                _ => None,
            }
        }
        b'b' => {
            c.literal(b"{\"bvar\":")?;
            let i = u32_nat(&mut c)?;
            c.literal(b",\"ie\":")?;
            let id = u28_id(&mut c)?;
            c.literal(b"}")?;
            let len = c.line_end()?;
            Some((FastOp::pack(TAG_BVAR, id, i, 0, 0), len))
        }
        b'c' => {
            c.literal(b"{\"const\":{\"name\":")?;
            let n = u32_nat(&mut c)?;
            c.literal(b",\"us\":[")?;
            let lstart = levels.len();
            if c.literal(b"]").is_none() {
                loop {
                    let Some(l) = u32_nat(&mut c) else {
                        levels.truncate(lstart);
                        return None;
                    };
                    levels.push(l);
                    if c.literal(b"]").is_some() {
                        break;
                    }
                    if c.literal(b",").is_none() {
                        levels.truncate(lstart);
                        return None;
                    }
                }
            }
            let Some(()) = c.literal(b"},\"ie\":") else {
                levels.truncate(lstart);
                return None;
            };
            let Some(id) = u28_id(&mut c) else {
                levels.truncate(lstart);
                return None;
            };
            let Some(()) = c.literal(b"}") else {
                levels.truncate(lstart);
                return None;
            };
            let Some(len) = c.line_end() else {
                levels.truncate(lstart);
                return None;
            };
            let lcount = (levels.len() - lstart) as u32;
            Some((FastOp::pack(TAG_CONST, id, n, lstart as u32, lcount), len))
        }
        b'i' if rest.get(3) == Some(&b'n') => {
            c.literal(b"{\"in\":")?;
            let id = u28_id(&mut c)?;
            if c.literal(b",\"str\":{\"pre\":").is_some() {
                let pre = u32_nat(&mut c)?;
                c.literal(b",\"str\":")?;
                let str_start = line_offset + c.at + 1;
                let part = c.plain_string()?;
                let str_len = part.len();
                c.literal(b"}}")?;
                let len = c.line_end()?;
                let s = u32::try_from(str_start).ok()?;
                let l = u32::try_from(str_len).ok()?;
                Some((FastOp::pack(TAG_NAME_STR, id, pre, s, l), len))
            } else {
                c.literal(b",\"num\":{\"i\":")?;
                let i = u32_nat(&mut c)?;
                c.literal(b",\"pre\":")?;
                let pre = u32_nat(&mut c)?;
                c.literal(b"}}")?;
                let len = c.line_end()?;
                Some((FastOp::pack(TAG_NAME_NUM, id, pre, i, 0), len))
            }
        }
        b'i' if rest.get(3) == Some(&b'l') => {
            c.literal(b"{\"il\":")?;
            let id = u28_id(&mut c)?;
            match c.peek(2)? {
                b's' => {
                    c.literal(b",\"succ\":")?;
                    let a = u32_nat(&mut c)?;
                    c.literal(b"}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_LEVEL_SUCC, id, a, 0, 0), len))
                }
                b'p' => {
                    c.literal(b",\"param\":")?;
                    let a = u32_nat(&mut c)?;
                    c.literal(b"}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_LEVEL_PARAM, id, a, 0, 0), len))
                }
                b'm' => {
                    c.literal(b",\"max\":[")?;
                    let x = u32_nat(&mut c)?;
                    c.literal(b",")?;
                    let y = u32_nat(&mut c)?;
                    c.literal(b"]}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_LEVEL_MAX, id, x, y, 0), len))
                }
                b'i' => {
                    c.literal(b",\"imax\":[")?;
                    let x = u32_nat(&mut c)?;
                    c.literal(b",")?;
                    let y = u32_nat(&mut c)?;
                    c.literal(b"]}")?;
                    let len = c.line_end()?;
                    Some((FastOp::pack(TAG_LEVEL_IMAX, id, x, y, 0), len))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_block(raw: &[u8], ops: &mut Vec<FastOp>, levels: &mut Vec<u32>) {
    ops.clear();
    levels.clear();
    let bytes = raw.strip_suffix(b"\n").unwrap_or(raw);
    let mut start = 0usize;
    loop {
        let rest = &bytes[start..];
        let len = if let Some((op, len)) = parse_fast_op(rest, start, levels) {
            ops.push(op);
            len
        } else {
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            ops.push(FastOp::raw(start as u32, len as u32));
            len
        };
        start += len;
        if start >= bytes.len() {
            break;
        }
        start += 1;
    }
}

/// Read `input` on a reader thread, pre-parse each 2 MiB block (inline when `threads == 1`, or in
/// parallel across `(threads - 1).min(2)` parser threads when `threads > 1`), and deliver
/// `ParsedBlock`s to `consume` in exact input order.
pub(crate) fn parsed_blocks(
    input: impl Read + Send,
    threads: usize,
    mut consume: impl FnMut(&ParsedBlock) -> Result<()>,
) -> Result<()> {
    if threads <= 1 {
        let (blocks_tx, blocks_rx) = mpsc::sync_channel::<Vec<u8>>(2);
        let (spent_tx, spent_rx) = mpsc::channel::<Vec<u8>>();
        return std::thread::scope(|scope| {
            let reader = std::thread::Builder::new()
                .name("read".into())
                .spawn_scoped(scope, move || read_blocks(input, blocks_tx, spent_rx))
                .map_err(|e| e.to_string())?;
            let mut ops = Vec::with_capacity(40_000);
            let mut levels = Vec::with_capacity(4_000);
            let result = (|| {
                for raw in blocks_rx {
                    parse_block(&raw, &mut ops, &mut levels);
                    let block = ParsedBlock { raw, ops, levels };
                    let r = consume(&block);
                    let ParsedBlock { raw, ops: o, levels: l } = block;
                    ops = o;
                    levels = l;
                    let _ = spent_tx.send(raw);
                    r?;
                }
                Ok(())
            })();
            let read = reader
                .join()
                .unwrap_or_else(|_| Err("input reader panicked".into()));
            result.and(read)
        });
    }
    let workers = (threads - 1).clamp(1, 2);
    let mut in_txs = Vec::with_capacity(workers);
    let mut in_rxs = Vec::with_capacity(workers);
    let mut out_txs = Vec::with_capacity(workers);
    let mut out_rxs = Vec::with_capacity(workers);
    let mut reuse_txs = Vec::with_capacity(workers);
    let mut reuse_rxs = Vec::with_capacity(workers);
    for _ in 0..workers {
        let (itx, irx) = mpsc::sync_channel::<Vec<u8>>(1);
        let (otx, orx) = mpsc::sync_channel::<ParsedBlock>(1);
        let (rtx, rrx) = mpsc::channel::<(Vec<FastOp>, Vec<u32>)>();
        in_txs.push(itx);
        in_rxs.push(irx);
        out_txs.push(otx);
        out_rxs.push(orx);
        reuse_txs.push(rtx);
        reuse_rxs.push(rrx);
    }
    let (raw_spent_tx, raw_spent_rx) = mpsc::channel::<Vec<u8>>();
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_blocks_rr(input, in_txs, raw_spent_rx))
            .map_err(|e| e.to_string())?;
        let mut parsers = Vec::with_capacity(workers);
        for ((irx, otx), rrx) in in_rxs.into_iter().zip(out_txs).zip(reuse_rxs) {
            let handle = std::thread::Builder::new()
                .name("parse".into())
                .spawn_scoped(scope, move || {
                    for raw in irx {
                        let (mut ops, mut levels) = rrx.try_recv().unwrap_or_else(|_| (Vec::with_capacity(40_000), Vec::with_capacity(4_000)));
                        parse_block(&raw, &mut ops, &mut levels);
                        if otx.send(ParsedBlock { raw, ops, levels }).is_err() {
                            break;
                        }
                    }
                })
                .map_err(|e| e.to_string())?;
            parsers.push(handle);
        }
        let result = (|| {
            let mut seq = 0usize;
            while let Ok(block) = out_rxs[seq % workers].recv() {
                consume(&block)?;
                let ParsedBlock { raw, ops, levels } = block;
                let _ = raw_spent_tx.send(raw);
                let _ = reuse_txs[seq % workers].send((ops, levels));
                seq += 1;
            }
            Ok(())
        })();
        drop(out_rxs);
        for handle in parsers {
            let _ = handle.join();
        }
        let read = reader
            .join()
            .unwrap_or_else(|_| Err("input reader panicked".into()));
        result.and(read)
    })
}

fn read_blocks_rr(
    mut input: impl Read,
    blocks: Vec<mpsc::SyncSender<Vec<u8>>>,
    spent: mpsc::Receiver<Vec<u8>>,
) -> Result<()> {
    let mut block = Vec::new();
    let mut filled = 0;
    let mut seq = 0usize;
    let workers = blocks.len();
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
                let _ = blocks[seq % workers].send(block);
            }
            return Ok(());
        }
        let start = filled;
        filled += n;
        if filled >= BLOCK_BYTES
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
            if blocks[seq % workers].send(std::mem::replace(&mut block, next)).is_err() {
                return Ok(());
            }
            seq += 1;
        }
    }
}

/// Read `input` on a separate thread and pass its lines to `consume` in
/// order, each with its number. `consume` gets the input from the start of
/// a line to the end of its block and returns the length of the line. Stops
/// at the first error, from reading or from `consume`.
pub(crate) fn lines(
    input: impl Read + Send,
    mut consume: impl FnMut(u64, &[u8]) -> Result<usize>,
) -> Result<()> {
    let (block_tx, block_rx) = mpsc::sync_channel::<Vec<u8>>(2);
    let (spent_tx, spent_rx) = mpsc::channel::<Vec<u8>>();
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_blocks(input, block_tx, spent_rx))
            .map_err(|e| e.to_string())?;
        let mut line_no = 0;
        let result = (|| {
            for block in &block_rx {
                let bytes = block.strip_suffix(b"\n").unwrap_or(&block);
                let mut start = 0;
                loop {
                    line_no += 1;
                    start += consume(line_no, &bytes[start..])?;
                    if start >= bytes.len() {
                        break;
                    }
                    start += 1;
                }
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
        for text in ["0", "7", "10", "1234567", "12345678", "123456789", "999999999999999", "1000000000000000", "18446744073709551615", "9999999999999999999"] {
            for tail in ["", "}", ",\"fn\":12345678}", "]}"] {
                let line = format!("{text}{tail}");
                let mut c = Exact::new(line.as_bytes());
                let expected = text.parse::<u64>().ok().filter(|_| text.len() <= 19);
                assert_eq!(c.natural(), expected, "{line}");
                if expected.is_some() {
                    assert_eq!(c.at, text.len());
                }
            }
        }
        for text in ["", "01", "00", "x1", "20000000000000000000"] {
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
