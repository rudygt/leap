module

/-!
# JSON values

The JSON grammar of RFC 8259 over the characters of one line, written for the trusted export format
(`Export/Format.lean`). A value is `null`, a boolean, a number (kept as its lexeme), a string, an array or an
object. Whitespace between tokens is space, tab, carriage return or line feed. A string's characters are any
character from U+0020 except `"` and `\`, or an escape: `\" \\ \/ \b \f \n \r \t`, or `\uXXXX` with four hex
digits, where a high surrogate must be followed by an escaped low surrogate and the pair denotes one character; a
lone surrogate is not a character. A number is an optional `-`, an integer part without leading zeros, an
optional fraction and an optional exponent. An object whose member names repeat is not a value.

This file is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Export

/-- A JSON value. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | number (lexeme : String)
  | string (s : String)
  | array (elements : List JValue)
  | object (members : List (String × JValue))

/-- A parser over the remaining characters. -/
abbrev Parser := StateT (List Char) Option

def next : Parser Char := fun
  | c :: rest => some (c, rest)
  | [] => none

def peek : Parser (Option Char) := fun s => some (s.head?, s)

def expect (c : Char) : Parser Unit := do
  if (← next) ≠ c then failure

def literal (w : List Char) : Parser Unit := fun s =>
  if w.isPrefixOf s then some ((), s.drop w.length) else none

def isWhitespace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

def whitespace : Parser Unit := modify (·.dropWhile isWhitespace)

def digits : Parser (List Char) := fun s => some (s.takeWhile Char.isDigit, s.dropWhile Char.isDigit)

/-- A number token, returned as its lexeme. -/
def number : Parser String := do
  let sign ← (do expect '-'; pure ['-']) <|> pure []
  let int ← digits
  if int = [] ∨ (2 ≤ int.length ∧ int.head? = some '0') then failure
  let frac ← (do
      expect '.'
      let f ← digits
      if f = [] then failure
      pure ('.' :: f)) <|> pure []
  let exp ← (do
      let e ← next
      if e ≠ 'e' ∧ e ≠ 'E' then failure
      let s ← (do
          let s ← next
          if s ≠ '+' ∧ s ≠ '-' then failure
          pure [s]) <|> pure []
      let d ← digits
      if d = [] then failure
      pure (e :: s ++ d)) <|> pure []
  pure (String.ofList (sign ++ int ++ frac ++ exp))

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex4 : Parser Nat := do
  let a ← next
  let b ← next
  let c ← next
  let d ← next
  match hexValue a, hexValue b, hexValue c, hexValue d with
  | some a, some b, some c, some d => pure (((a * 16 + b) * 16 + c) * 16 + d)
  | _, _, _, _ => failure

def charOf (n : Nat) : Parser Char :=
  if n.isValidChar then pure (Char.ofNat n) else failure

/-- The character of an escape, after its backslash. -/
def escape : Parser Char := do
  match ← next with
  | '"' => pure '"'
  | '\\' => pure '\\'
  | '/' => pure '/'
  | 'b' => pure (Char.ofNat 8)
  | 'f' => pure (Char.ofNat 12)
  | 'n' => pure '\n'
  | 'r' => pure '\r'
  | 't' => pure '\t'
  | 'u' =>
    let h ← hex4
    if 0xD800 ≤ h ∧ h ≤ 0xDBFF then
      literal ['\\', 'u']
      let l ← hex4
      if ¬ (0xDC00 ≤ l ∧ l ≤ 0xDFFF) then failure
      charOf (0x10000 + (h - 0xD800) * 0x400 + (l - 0xDC00))
    else if 0xDC00 ≤ h ∧ h ≤ 0xDFFF then failure
    else charOf h
  | _ => failure

/-- The characters of a string up to its closing quote, at most `fuel` of them. -/
def stringChars : (fuel : Nat) → Parser (List Char)
  | 0 => failure
  | fuel + 1 => do
    match ← next with
    | '"' => pure []
    | '\\' =>
      let c ← escape
      pure (c :: (← stringChars fuel))
    | c =>
      if c.toNat < 0x20 then failure
      pure (c :: (← stringChars fuel))

/-- A string token after its opening quote is consumed by `expect '"'`. -/
def string : Parser String := do
  expect '"'
  let s ← get
  pure (String.ofList (← stringChars (s.length + 1)))

/-- At most `fuel` repetitions of `p`, as many as succeed. -/
def many {α : Type} (p : Parser α) : (fuel : Nat) → Parser (List α)
  | 0 => pure []
  | fuel + 1 => (do
      let x ← p
      pure (x :: (← many p fuel))) <|> pure []

/-- A comma-separated list of `p` between `open` and `close`, at most `fuel` long. -/
def delimited {α : Type} (opening closing : Char) (p : Parser α) (fuel : Nat) : Parser (List α) := do
  expect opening
  whitespace
  if (← peek) = some closing then
    expect closing
    pure []
  else
    let first ← p
    let rest ← many (do whitespace; expect ','; p) fuel
    whitespace
    expect closing
    pure (first :: rest)

/-- A value, nested at most `fuel` deep, with the whitespace around it. -/
def value : (fuel : Nat) → Parser JValue
  | 0 => failure
  | fuel + 1 => do
    whitespace
    let s ← get
    let v ← match s.head? with
      | some '{' => do
        let members ← delimited '{' '}' (do
            whitespace
            let k ← string
            whitespace
            expect ':'
            let v ← value fuel
            pure (k, v)) s.length
        if (members.map Prod.fst).Nodup then pure (JValue.object members) else failure
      | some '[' => do pure (JValue.array (← delimited '[' ']' (value fuel) s.length))
      | some '"' => do pure (JValue.string (← string))
      | some 't' => do literal "true".toList; pure (JValue.bool true)
      | some 'f' => do literal "false".toList; pure (JValue.bool false)
      | some 'n' => do literal "null".toList; pure JValue.null
      | _ => do pure (JValue.number (← number))
    whitespace
    pure v

/-- The value of a whole line. -/
def parseLine (line : List Char) : Option JValue :=
  match (value (line.length + 1)).run line with
  | some (v, []) => some v
  | _ => none

end Leap.Export
