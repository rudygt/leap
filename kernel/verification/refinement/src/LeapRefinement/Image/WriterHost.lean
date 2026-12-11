module

public import LeapRefinement.Image.Writer
public import LeapRefinement.Image.PageCache

/-!
# Uncached storage predicates for the base encoder

The encoder's storage reads (`storage/producer.rs`) are extracted with their bodies, so their
behaviour is proved from the extracted definitions rather than assumed as host laws. This file
provides the shared predicates used by the writer statements:

- `ProvAt`, `MapProvAt`: a base or map's image cache belongs to one `PagesHandle` family.
- `BaseUncached`, `ArenaUncached`: entry `i` read through `Base::get_uncached` /
  `Arena::get_uncached` and `EntryRef::as_ref`.
- `LocalEntries`, `Shadowed`: local-overlay entries and shadowed/removed keys of a `storage::Map`.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- A base's image cache, if it has one, is in the given family: the caches of one `Pages.new`
call of `inst` over `image` with `len` records. -/
def ProvAt {T : Type} (inst : Kernel.storage.PageRecord T)
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) (b : Kernel.storage.Base T) : Prop :=
  ∀ fl p, b.flat = some fl → fl.pages = some p → PagesHandle inst image len p

/-- A map's flat cache, if it has one, is in the given family. -/
def MapProvAt {K V : Type} (inst : Kernel.storage.PageRecord (K × V))
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize) (m : Kernel.storage.Map K V) : Prop :=
  ∀ fa, m.flat = some fa → ProvAt inst image len fa.entries

/-- Entry `i` of a base read without populating page caches (`Base::get_uncached`). -/
def BaseUncached {T : Type} (inst : Kernel.storage.PageRecord T)
    (b : Kernel.storage.Base T) (i : Usize) (v : T) : Prop :=
  ∃ er, Kernel.storage.producer.Base.get_uncached inst b i = Result.ok er ∧
    Kernel.storage.producer.EntryRef.as_ref er = Result.ok v

/-- Entry `i` of an arena read without populating page caches (`Arena::get_uncached`). -/
def ArenaUncached {T : Type} (inst : Kernel.storage.PageRecord T)
    (a : Kernel.verified_arena.Arena T) (i : Usize) (v : T) : Prop :=
  ∃ er, Kernel.storage.producer.Arena.get_uncached inst a i = Result.ok er ∧
    Kernel.storage.producer.EntryRef.as_ref er = Result.ok v

/-- The local entries of a map, in any order. -/
def LocalEntries {K V : Type} (m : Kernel.storage.Map K V) (l : List (K × V)) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ e, e ∈ l ↔ e ∈ m.«local».contents.entries

/-- Whether a key is shadowed by a local entry or removed. -/
def Shadowed {K V : Type} (m : Kernel.storage.Map K V) (k : K) : Prop :=
  (∃ v, (k, v) ∈ m.«local».contents.entries) ∨ k ∈ m.removed.map.contents.entries.map Prod.fst

end Leap.Image
