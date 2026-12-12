module

public import LeapRefinement.Transfer.Twin.NbeViewDecodeView

/-! Transfer for `nbe.View.view_node`. It sits on its own because it needs both the view accessors
(`NbeViewImpl`) and 3b's `decode_view` wrapper (`NbeViewDecodeView`), and the latter already imports the
former. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `View::view_node` on a cursor of legal replies gives the source equation: the packed node
looked up in the view's slice, then decoded against the view. -/
theorem nbe.View.view_node_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hp : ArenaWF self.t.scope.packed)
    (hw : ArenaWF self.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.view_node self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.view_node self e).entry q = ok (r, rest)) :
    nbe.View.view_node self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.view_node.eq_body] at h
  unfold nbe.View.view_node
  obtain ⟨a, mid, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a := nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  exact scope_backend.PackedNode.decode_view.i3346519130_src hw hqm h

end Leap.Host.Transfer

end
