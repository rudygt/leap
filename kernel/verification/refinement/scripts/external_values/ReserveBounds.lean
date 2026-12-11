import Kernel.FunsExternal
import Init.Data.Nat.Power2.Lemmas
open Aeneas Aeneas.Std Result Kernel

namespace ReserveBounds

/-- Count the payload and at least one control byte per bucket. -/
theorem layoutLowerBound (needed buckets entrySize ctrlOffset total limit : Nat)
    (room : needed ≤ buckets) (payload : buckets * entrySize ≤ ctrlOffset)
    (controls : ctrlOffset + buckets ≤ total) (valid : total ≤ limit) :
    needed ≤ limit ∧ needed * (entrySize + 1) ≤ limit := by
  have full : needed * (entrySize + 1) ≤ limit := calc
    _ ≤ buckets * (entrySize + 1) := Nat.mul_le_mul_right _ room
    _ = buckets * entrySize + buckets := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ ctrlOffset + buckets := Nat.add_le_add_right payload _
    _ ≤ limit := controls.trans valid
  exact ⟨le_trans (by simpa using Nat.mul_le_mul_left needed (by omega : 1 ≤ entrySize + 1)) full, full⟩

theorem linkedReturns {K V S A H : Type} (eqK : core.cmp.Eq K)
    (hashK : core.hash.Hash K) (build : core.hash.BuildHasher S H)
    (m : std.collections.hash.map.HashMap K V S A) (additional sz : Usize)
    (actual : core.mem.size_of (K × V) = ok sz)
    (room : m.contents.entries.length + additional.val ≤ Usize.max / 2)
    (bytes : (m.contents.entries.length + additional.val) * (sz.val + 1) ≤ Usize.max / 2) :
    std.collections.hash.map.HashMap.reserve eqK hashK build m additional = ok m := by
  simp [std.collections.hash.map.HashMap.reserve, actual, room, bytes]

theorem requests (size : Nat) (hs : size ≤ 2^64-1) :
    max (size / 54 / 24) 64 ≤ 14233598822306752 ∧
    max (size / 54 / 128) 64 ≤ 2668799779182516 := by omega

/-- On the resize branch the capacity bias for an existing table is bounded, even with tombstones. -/
theorem resizeRequest (items full : Nat) (resize : full / 2 < items) :
    max items (full + 1) ≤ 2 * items := by omega

theorem siteLayout (localCount additional cap buckets entrySize : Nat)
    (hn : localCount ≤ 1) (ha : additional ≤ 14233598822306752)
    (hc : cap ≤ 2 * (localCount + additional)) (he : entrySize ≤ 40)
    (policy : buckets ≤ 16 ∨ buckets = (cap * 8 / 7).nextPowerOfTwo) :
    cap * 8 ≤ 2^64 - 1 ∧ buckets ≤ 2^55 ∧
    buckets * entrySize + 15 + buckets + 16 ≤ (2^63-1) - 15 := by
  have adjusted : cap * 8 / 7 ≤ 2^55 := by omega
  have rounding : buckets ≤ 2^55 := by
    rcases policy with small | rfl
    · omega
    · exact Nat.nextPowerOfTwo_le adjusted ⟨55, rfl⟩
  have h := Nat.mul_le_mul rounding he
  norm_num at h ⊢
  omega

end ReserveBounds
#print axioms ReserveBounds.layoutLowerBound
#print axioms ReserveBounds.linkedReturns
#print axioms ReserveBounds.requests
#print axioms ReserveBounds.resizeRequest
#print axioms ReserveBounds.siteLayout
