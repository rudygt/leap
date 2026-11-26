import Lean

/-!
`leap-views LIST`: lean-rt's typed views (`elab/lean-rt/src/views.rs`) of the types `LIST` names, one per line as
`NAME [as MARKER] [hosted]`: the Rust marker type `MARKER` (by default the name's components after `Lean`, joined)
names the type, and `hosted` marks a type whose values may be host handles. Each constructor's layout is the one
stock's compiler stored for it (`Lean.Compiler.LCNF.getCtorLayout`): object fields, `USize` fields and scalars at their
offsets, irrelevant fields dropped. A type with computed fields is laid out as its implementation (`T._impl`), a
structure with one relevant field as that field (`hasTrivialImpureStructure?`). A type's parameters become the marker's
type parameters `T0`, `T1`, …, which fields of a parameter's type have.
-/

open Lean Meta Compiler.LCNF

structure VEntry where
  name : Name
  marker : String
  hosted : Bool

def rustKeywords : List String :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
   "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
   "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box",
   "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen"]

/-- Methods every handle has (`Ref<'a, T>`), which a field accessor must not shadow. -/
def handleMethods : List String :=
  ["raw", "to_owned", "erase", "cast", "same", "is_scalar", "unbox", "index", "tag", "obj_tag", "is_external",
   "is_shared", "addr", "obj_field", "usize_field", "scalar_at", "hosted_tag", "hosted_field", "hosted_scalar", "view",
   "this", "clone", "new"]

def isIdent (s : String) : Bool :=
  !s.isEmpty && !(s.front.isDigit) && s.all fun c => c.isAlphanum || c == '_'

def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper then
      unless out.isEmpty || out.back == '_' do out := out.push '_'
      out := out.push c.toLower
    else
      out := out.push c
  return out

def camel (s : String) : String :=
  String.join <| (s.splitOn "_").map String.capitalize

/-- An accessor's or builder parameter's name for field `n` (field `i` of its constructor). -/
def fieldName (n : Name) (i : Nat) : String :=
  let s := match n with
    | .str .anonymous s => snake ((s.replace "?" "").replace "!" "" |>.replace "'" "_prime")
    | _ => ""
  if !isIdent s then s!"field{i}"
  else if rustKeywords.contains s || handleMethods.contains s then s ++ "_"
  else s

/-- The default Rust marker of type `n`: its components after `Lean`, joined. -/
def defaultMarker (n : Name) : String :=
  let cs := n.components.map toString
  let cs := if cs.head? == some "Lean" && cs.length > 1 then cs.tail! else cs
  String.join (cs.map String.capitalize)

/-- What the generator knows of each viewed type: its marker and its type parameters (the indices of its parameters
that are types or type families; instance and value parameters are not part of the marker). -/
abbrev Known := NameMap (String × Array Nat)

/-- The indices of `iv`'s parameters that are types or type families. -/
def typeParams (iv : InductiveVal) : MetaM (Array Nat) :=
  forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      let ty ← inferType xs[i]
      if ← forallTelescopeReducing ty fun _ b => return b.isSort then out := out.push i
    return out

/-- The names `T0`, `T1`, … of the type parameters `tps` among the parameters `xs`. -/
def paramNames (xs : Array Expr) (tps : Array Nat) : Std.HashMap FVarId String := Id.run do
  let mut m := {}
  for h : k in [0:tps.size] do
    m := m.insert xs[tps[k]]!.fvarId! s!"T{k}"
  return m

/-- The Rust marker of a value of type `ty`: a viewed type's (applied to its arguments' markers), a container's of its
elements', `Ti` for the viewed type's own parameter `i` (`params`), or `Any`. A structure of one relevant field is that
field, and a definition that is not a viewed type (an abbreviation such as `LMVarId` or `NameMap`) is unfolded. -/
partial def tyMarker (known : Known) (params : Std.HashMap FVarId String) (ty : Expr) : MetaM String := do
  let ty := (← instantiateMVars ty).consumeMData.headBeta
  match ty.getAppFn with
  | .fvar f => return params.getD f "Any"
  | .lam .. =>
    -- A type family's argument (`β` in `Impl α β`): its value when it does not depend on the index.
    lambdaTelescope ty fun xs b => do
      if xs.any (b.containsFVar ·.fvarId!) then return "Any" else tyMarker known params b
  | .const n _ =>
    let args := ty.getAppArgs
    if let some (m, tps) := known.find? n then
      if tps.isEmpty then return m
      if tps.any (· ≥ args.size) then return "Any"
      let ps ← tps.mapM fun i => tyMarker known params args[i]!
      return s!"{m}<{", ".intercalate ps.toList}>"
    if n == ``ST.Ref && args.size == 2 then return s!"StRef<{← tyMarker known params args[1]!}>"
    match n, args with
    | ``Array, #[a] => return s!"Array<{← tyMarker known params a}>"
    | ``List, #[a] => return s!"List<{← tyMarker known params a}>"
    | ``Option, #[a] => return s!"Opt<{← tyMarker known params a}>"
    | ``Prod, #[a, b] => return s!"Prod<{← tyMarker known params a}, {← tyMarker known params b}>"
    | ``Nat, _ => return "Nat"
    | ``String, _ => return "Str"
    | _, _ =>
      if let some t ← hasTrivialImpureStructure? n then
        let .ctorInfo ci ← getConstInfo t.ctorName | return "Any"
        if args.size < t.numParams then return "Any"
        let fieldsTy ← Meta.instantiateForall ci.type args[:t.numParams]
        return ← forallTelescopeReducing fieldsTy fun xs _ => do
          tyMarker known params (← xs[t.fieldIdx]!.fvarId!.getType)
      match ← unfoldDefinition? ty with
      | some ty' => tyMarker known params ty'
      | none => return "Any"
  | _ => return "Any"

def scalarType (sz : Nat) (leanTy : Expr) : String :=
  match sz, leanTy.consumeMData.getAppFn.constName? with
  | 1, some ``Bool => "bool"
  | 1, _ => "u8"
  | 2, _ => "u16"
  | 4, some ``Float32 => "f32"
  | 4, _ => "u32"
  | 8, some ``Float => "f64"
  | _, _ => "u64"

/-- One relevant field of a constructor: its accessor name, Lean type, and place. -/
inductive VField where
  | obj (name : String) (lean : String) (marker : String) (i : Nat)
  | usize (name : String) (lean : String) (i : Nat)
  | scalar (name : String) (lean : String) (rust : String) (off : Nat)

structure VCtor where
  name : Name
  /-- The constructor the runtime builds: `name` or its implementation. -/
  runtime : Name
  variant : String
  layout : CtorLayout
  fields : Array VField

def ctorOf (known : Known) (tps : Array Nat) (ctor : Name) : MetaM VCtor := do
  let env ← getEnv
  let runtime := if env.contains (ctor ++ `_impl) then ctor ++ `_impl else ctor
  let layout ← getCtorLayout runtime
  let .ctorInfo info ← getConstInfo runtime | throwError "{runtime} is not a constructor"
  let .ctorInfo source ← getConstInfo ctor | throwError "{ctor} is not a constructor"
  -- An implementation's constructor takes the computed fields first, then the constructor's own.
  let computed := info.numFields - source.numFields
  forallTelescopeReducing info.type fun xs _ => do
    let params := paramNames xs tps
    let own ← (List.range source.numFields).mapM fun j =>
      return fieldName (← xs[info.numParams + computed + j]!.fvarId!.getDecl).userName j
    let mut fields := #[]
    for j in [0:info.numFields] do
      let x := xs[info.numParams + j]!
      let decl ← x.fvarId!.getDecl
      let name := if j < computed then
          let n := fieldName decl.userName j
          if own.contains n then n ++ "_computed" else n
        else own[j - computed]!
      let lean := (toString (← ppExpr decl.type)).replace "\n" " "
      match layout.fieldInfo[j]! with
      | .object i _ => fields := fields.push (.obj name lean (← tyMarker known params decl.type) i)
      | .usize i => fields := fields.push (.usize name lean i)
      | .scalar sz off _ => fields := fields.push (.scalar name lean (scalarType sz decl.type) off)
      | .spilled .. => throwError "generating a Rust view of spilled field {name} in {ctor} is unsupported"
      | .erased | .void => pure ()
    let variant := match ctor with
      | .str _ s => camel (snake s)
      | _ => "Ctor"
    return { name := ctor, runtime, variant, layout, fields }

def docField : VField → String
  | .obj n l _ _ | .usize n l _ | .scalar n l _ _ => s!"    /// `{n} : {l}`\n"

/-- The accessors of `c`'s fields on `self`, a `Ref<'a, _>` of a value it built (`this` the expression for it). -/
def accessors (c : VCtor) (hosted : Bool) (this : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let (cidx, size, n) := (info.cidx, info.size, info.size + info.usize)
  let mut out := ""
  for f in c.fields do
    out := out ++ docField f ++ "    #[inline(always)]\n"
    out := out ++ match f, hosted with
      | .obj name _ m i, false =>
        s!"    pub fn {name}(self) -> Ref<'a, {m}> \{ unsafe \{ {this}.obj_field({cidx}, {size}, {i}) } }\n"
      | .obj name _ m i, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<Ref<'a, {m}>> \{ unsafe \{ {this}.hosted_field(rt, {cidx}, {size}, {i}) } }\n"
      | .usize name _ i, _ =>
        s!"    pub fn {name}(self) -> usize \{ unsafe \{ {this}.usize_field({cidx}, {size}, {i}) } }\n"
      | .scalar name _ t off, false =>
        s!"    pub fn {name}(self) -> {t} \{ unsafe \{ {this}.scalar_at({cidx}, {size}, {n}, {off}) } }\n"
      | .scalar name _ t off, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<{t}> \{ unsafe \{ {this}.hosted_scalar(rt, {cidx}, {size}, {n}, {off}) } }\n"
  return out

/-- A builder of `c`'s values from their relevant fields, named `fnName`. -/
def builder (c : VCtor) (fnName : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let params := c.fields.toList.map fun
    | .obj name _ t _ => s!"{name}: Obj<{t}>"
    | .usize name _ _ => s!"{name}: usize"
    | .scalar name _ t _ => s!"{name}: {t}"
  let mut out := s!"    /// `{c.name}`\n    pub fn {fnName}({", ".intercalate params}) -> Self \{\n"
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then
    return out ++ s!"        unsafe \{ Obj::scalar({info.cidx}).cast() }\n    }\n"
  let objs := c.fields.toList.filterMap fun | .obj name .. => some s!"{name}.erase()" | _ => none
  out := out ++ s!"        let mut o = Obj::ctor::<{objs.length}>({info.cidx}, [{", ".intercalate objs}], {8 * info.usize + info.ssize});\n"
  for f in c.fields do
    match f with
    | .usize name _ i => out := out ++ s!"        o.set_usize_field({i}, {name});\n"
    | .scalar name _ _ off => out := out ++ s!"        o.set_scalar_field({info.size + info.usize}, {off}, {name});\n"
    | .obj .. => pure ()
  return out ++ "        unsafe { o.cast() }\n    }\n"

/-- A builder's name: `base` for a constructor the runtime builds itself, `base_impl` for the implementation of a
constructor with computed fields (`T.c._impl`), whose builder takes the computed fields' values first. -/
def builderName (c : VCtor) (base : String) : String :=
  if c.runtime == c.name then base
  else if base.back == '_' then String.join (base.toList.dropLast.map toString) ++ "_impl"
  else base ++ "_impl"

/-- `s` without the `_` that escapes a keyword or a handle method. -/
def unescape (s : String) : String :=
  if s.back == '_' then String.join (s.toList.dropLast.map toString) else s

/-- An owned, exclusive constructor of `c` as `ty` (`TypeMut` of marker type `mt`, its parameters `tps`): its object
fields taken and replaced, its scalars set, in place. -/
def mutator (c : VCtor) (ty : String) (mt : String) (tps : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let n := info.size + info.usize
  let mut out := s!"/// A `{c.name}`, owned and exclusive: its fields are taken and set in place.\npub struct {ty}(Obj<{mt}>);\n\n"
  let generics := if tps.isEmpty then "" else s!"<{tps}>"
  out := out ++ s!"impl{generics} {ty} \{\n    /// The value, borrowed.\n    #[inline(always)]\n    pub fn get(&self) -> Ref<'_, {mt}> \{ self.0.borrow() }\n    #[inline(always)]\n    pub fn into_obj(self) -> Obj<{mt}> \{ self.0 }\n"
  for f in c.fields do
    out := out ++ match f with
      | .obj name l m i =>
        s!"    /// `{name} : {l}`, a boxed 0 left in its place.\n    #[inline(always)]\n    pub fn take_{unescape name}(&mut self) -> Obj<{m}> \{ unsafe \{ self.0.take_field({i}).cast() } }\n" ++
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: Obj<{m}>) \{ unsafe \{ self.0.set_field({i}, v.erase()) } }\n"
      | .usize name _ i =>
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: usize) \{ unsafe \{ self.0.set_usize_at({i}, v) } }\n"
      | .scalar name _ t off =>
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: {t}) \{ unsafe \{ self.0.set_scalar_at({n}, {off}, v) } }\n"
  return out ++ "}\n\n"

/-- `Clone` and `Copy` for a view type that holds a `Ref` (deriving them would require them of the parameters). -/
def copyImpls (ty : String) (generics : String) : String :=
  s!"impl<{generics}> Clone for {ty} \{\n    #[inline(always)]\n    fn clone(&self) -> Self \{ *self }\n}\n\nimpl<{generics}> Copy for {ty} \{}\n\n"

def emitType (known : Known) (e : VEntry) : MetaM (String × Array VCtor) := do
  let m := e.marker
  let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
  let typeIdx := (known.find? e.name).get!.2
  let ts := (List.range typeIdx.size).map (s!"T{·}")
  -- The marker applied to its parameters, and the parameters after a lifetime.
  let mt := if ts.isEmpty then m else s!"{m}<{", ".intercalate ts}>"
  let tps := String.join (ts.map (", " ++ ·))
  let tparams := if ts.isEmpty then "" else s!"<{", ".intercalate ts}>"
  if let some t ← hasTrivialImpureStructure? e.name then
    let .ctorInfo ci ← getConstInfo t.ctorName | unreachable!
    let target ← forallTelescopeReducing ci.type fun xs _ => do
      let params := paramNames xs typeIdx
      tyMarker known params (← xs[t.numParams + t.fieldIdx]!.fvarId!.getType)
    return (s!"/// `{e.name}`, represented as its one relevant field.\npub type {mt} = {target};\n\n", #[])
  let ctors ← iv.ctors.toArray.mapM (ctorOf known typeIdx)
  let mut out := if ts.isEmpty then s!"/// `{e.name}`\npub enum {m} \{}\n\n"
    else s!"/// `{e.name}`\npub struct {mt}(PhantomData<fn() -> ({String.join (ts.map (· ++ ", "))})>);\n\n"
  if h : ctors.size = 1 then
    let c := ctors[0]
    out := out ++ s!"impl<'a{tps}> Ref<'a, {mt}> \{\n{accessors c e.hosted "self"}}\n\n"
    out := out ++ s!"impl{tparams} Obj<{mt}> \{\n{builder c (builderName c "new")}}\n\n"
    -- A constructor with computed fields keeps them only as its builder computes them: no field changes in place.
    unless e.hosted || c.fields.isEmpty || c.runtime != c.name do
      let ty := s!"{m}Mut{tparams}"
      out := out ++ mutator c ty mt (String.intercalate ", " ts)
      out := out ++ s!"impl{tparams} Obj<{mt}> \{\n    /// The value, exclusive: itself when it is, else a copy sharing its fields.\n    pub fn into_mut(self) -> {ty} \{ {m}Mut(self.unshared_obj()) }\n}\n\n"
    return (out, ctors)
  let viewTy := s!"{m}View"
  let enumeration := ctors.all (·.fields.isEmpty)
  -- An enumeration's view holds no value.
  let vt := if enumeration then viewTy else s!"{viewTy}<'a{tps}>"
  if enumeration then
    out := out ++ s!"/// A `{e.name}` by its constructor.\n#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum {vt} \{\n"
  else
    out := out ++ s!"/// A `{e.name}` by its constructor.\npub enum {vt} \{\n"
  for c in ctors do
    if c.fields.isEmpty then out := out ++ s!"    {c.variant},\n"
    else out := out ++ s!"    {c.variant}({m}{c.variant}<'a{tps}>),\n"
  out := out ++ "}\n\n"
  unless enumeration do out := out ++ copyImpls vt s!"'a{tps}"
  for c in ctors do
    unless c.fields.isEmpty do
      let st := s!"{m}{c.variant}<'a{tps}>"
      out := out ++ s!"/// A `{c.name}`.\npub struct {st}(Ref<'a, {mt}>);\n\n" ++ copyImpls st s!"'a{tps}"
      out := out ++ s!"impl<'a{tps}> {st} \{\n    #[inline(always)]\n    pub fn this(self) -> Ref<'a, {mt}> \{ self.0 }\n"
      out := out ++ accessors c e.hosted "self.0" ++ "}\n\n"
  let arms := ctors.toList.map fun c =>
    if c.fields.isEmpty then s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant},\n"
    else s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant}({m}{c.variant}(self)),\n"
  let arms := String.join arms
  out := out ++ s!"impl<'a{tps}> Ref<'a, {mt}> \{\n    /// The value by its constructor.\n    #[inline(always)]\n"
  if e.hosted then
    out := out ++ s!"    pub fn view<H: Host>(self, rt: &mut Rt<H>) -> R<{vt}> \{\n        Ok(match self.hosted_tag(rt)? \{\n{arms}            t => return trap(format!(\"a {e.name} of constructor index \{t}\")),\n        })\n    }\n}\n\n"
  else
    out := out ++ s!"    pub fn view(self) -> {vt} \{\n        match self.obj_tag() \{\n{arms}            t => unreachable!(\"a {e.name} of constructor index \{t}\"),\n        }\n    }\n}\n\n"
  out := out ++ s!"impl{tparams} Obj<{mt}> \{\n"
  for c in ctors do
    let n := match c.name with | .str _ s => fieldName (.str .anonymous s) 0 | _ => "ctor"
    out := out ++ builder c (builderName c n)
  out := out ++ "}\n\n"
  unless e.hosted || enumeration || ctors.any (fun c => c.runtime != c.name) do
    let tl := String.intercalate ", " ts
    out := out ++ s!"/// A `{e.name}`, owned and exclusive, by its constructor.\npub enum {m}Mut{tparams} \{\n"
    for c in ctors do
      if c.fields.isEmpty then out := out ++ s!"    {c.variant},\n"
      else out := out ++ s!"    {c.variant}({m}{c.variant}Mut{tparams}),\n"
    out := out ++ "}\n\n"
    for c in ctors do
      unless c.fields.isEmpty do out := out ++ mutator c s!"{m}{c.variant}Mut{tparams}" mt tl
    let arms := String.join <| ctors.toList.map fun c =>
      if c.fields.isEmpty then s!"            {c.layout.ctorInfo.cidx} => \{ drop(self); {m}Mut::{c.variant} }\n"
      else s!"            {c.layout.ctorInfo.cidx} => {m}Mut::{c.variant}({m}{c.variant}Mut(self.unshared_obj())),\n"
    out := out ++ s!"impl{tparams} Obj<{mt}> \{\n    /// The value by its constructor, exclusive: itself when it is, else a copy sharing its fields.\n    pub fn into_mut(self) -> {m}Mut{tparams} \{\n        match self.borrow().obj_tag() \{\n{arms}            t => unreachable!(\"a {e.name} of constructor index \{t}\"),\n        }\n    }\n}\n\n"
  return (out, ctors)

def run (entries : Array VEntry) : MetaM String := do
  let mut known : Known := {}
  let mut seen : Std.HashMap String Name := {}
  for e in entries do
    if let some other := seen[e.marker]? then throwError "{e.name} and {other} have the same marker {e.marker}"
    seen := seen.insert e.marker e.name
    let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
    known := known.insert e.name (e.marker, ← typeParams iv)
  let mut body := ""
  let mut layouts := ""
  for e in entries do
    let (out, ctors) ← emitType known e
    body := body ++ out
    for c in ctors do
      let i := c.layout.ctorInfo
      layouts := layouts ++ s!"    Layout \{ name: \"{c.runtime}\", cidx: {i.cidx}, size: {i.size}, usize: {i.usize}, ssize: {i.ssize} },\n"
  let header := "//! Generated by `lake exe leap-views ../lean-rt/src/views.list` in `elab/lean-meta` (`Views.lean`); the test\n//! `views_are_current` checks that it is current. Typed views of the Lean types `views.list` names, at the layouts\n//! stock's compiler gives them.\n#![allow(clippy::all, unused_mut, unused_imports)]\nuse crate::interp::{trap, Host, R, Rt};\nuse crate::obj::{Any, Obj, Ref};\nuse crate::view::{Array, Layout, List, Nat, Opt, Prod, StRef, Str};\nuse std::marker::PhantomData;\n\n"
  return header ++ body ++ s!"/// The constructors these views read, as every compiled use must build them.\npub const LAYOUTS: &[Layout] = &[\n{layouts}];\n"

def parseEntry (l : String) : Option VEntry :=
  match (l.splitOn " ").filter (!·.isEmpty) with
  | [n] => some { name := n.toName, marker := defaultMarker n.toName, hosted := false }
  | [n, "hosted"] => some { name := n.toName, marker := defaultMarker n.toName, hosted := true }
  | [n, "as", m] => some { name := n.toName, marker := m, hosted := false }
  | [n, "as", m, "hosted"] => some { name := n.toName, marker := m, hosted := true }
  | _ => none

unsafe def main (args : List String) : IO Unit := do
  let [list] := args | throw <| IO.userError "usage: leap-views LIST"
  let mut entries := #[]
  for l in ← IO.FS.lines list do
    if (l.splitOn " ").all (·.isEmpty) then continue
    let some e := parseEntry l | throw <| IO.userError s!"{list}: not `NAME [as MARKER] [hosted]`: {l}"
    entries := entries.push e
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }, { module := `LeapMeta }] {}
  let ctx : Core.Context := { fileName := "<views>", fileMap := default, maxHeartbeats := 0 }
  let (out, _) ← (run entries).run' {} |>.toIO ctx { env }
  IO.print out
