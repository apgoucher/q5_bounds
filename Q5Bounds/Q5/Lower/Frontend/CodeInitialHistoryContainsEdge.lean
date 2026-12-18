import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

/-! # Old edges persist in the later order

The ordered pair coding an old edge lies in the early regular level.
This fixes the pair under the graph. Move its membership in the
earlier order using the graph entry for that order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf Site pad ap comp carry get)
open Order.Compose (Hit done level memOfIn)
open Search.Reflection.Operation.Forward.Joint
open HeadForcing.Dependent.Transition
open private Symmetry.Image.pairIn from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
open private Exclusion.diagonallyLow Exclusion.fixedLevel
  from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt
open private Coverage.stageRegular from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage

variable {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q u v z M : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem pairAtLevel (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (h : Pf Γ (level (α 5) M) 0) (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) : Pf Γ (.mem z M) (2^224) := by
  have F : Decide.CheckRank.Frame Γ (α 5) M :=
    ⟨Short.Projected.siteGround s.low,Coverage.stageRegular s.low,pad h (by decide)⟩
  have low (a : Fin n) (i : Pf Γ (.mem a C) 0) : Pf Γ (.mem a M) (2^221) :=
    pad (memOfIn F.layer.unif h (Exclusion.diagonallyLow s.low i)) (by decide)
  have g : Hit Γ (ex (empty 0)) 512 := ⟨s.early.zero,of_decide_eq_true rfl⟩
  have i := Order.added (empty 0) Γ
  have a := Symmetry.Image.pairIn (x:=u.succ) (y:=v.succ) (z:=0) (j:=z.succ) (F.map i)
    (s.map i).graph.upper.pairs g.opened.pf (carry i (low u hu)) (carry i (low v hv))
    (pad (carry i o) (by decide))
  exact pad (g.elim (p:=.mem z M) (done a) (of_decide_eq_true rfl)) (by decide)

private theorem pairFixed (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) : Pf Γ (entry (α 0) z z) (2^225) := by
  have lev := s.graph.upper.total (α 5)
  have i := Order.added (level (α 5).succ 0) Γ
  have k := s.map i
  have a := pairAtLevel (M:=0) (u:=u.succ) (v:=v.succ) (z:=z.succ) k
    lev.opened.pf (carry i hu) (carry i hv) (carry i o)
  have g := Exclusion.fixedLevel (U:=0) k.graph.toCore lev.opened.pf
  have l : Pf _ ((HF.Formula.mem z.succ 0).imp (entry (α 0).succ z.succ z.succ)) 743 :=
    (g.allE z.succ).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (lev.elim (p:=entry (α 0) z z) (done (ap l a)) (of_decide_eq_true rfl)) (by decide)

private theorem movePair (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 0) (hv : Pf Γ (.mem v C) 0)
    (o : Pf Γ (opair u v z) 24) (m : Pf Γ (.mem z B) 24) :
    Pf Γ (entry B' u v) (2^226) := by
  have e := pairFixed (u:=u) (v:=v) (z:=z) s hu hv o
  have k := applyTwo (P:=.mem 0 1) (by decide) s.graph.part.test e
    (pad s.images.order (by decide))
  have a : Pf Γ (.mem z B') (2^225+125) := ap (k.left (of_decide_eq_true rfl)) m
  unfold entry
  exact pad (Deriv.exI z (o.andI a (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem Scope.edgeAt {d : Nat} (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 512) (hv : Pf Γ (.mem v C) 512)
    (h : Pf Γ (entry B u v) d) :
    Pf Γ (entry B' u v) (max d (2^226)+2048) := by
  let P := HF.Formula.mem u C
  let Q := HF.Formula.mem v C
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have a := comp j k
  have z : Hit (Q :: P :: Γ) (entry B u v) d :=
    ⟨Order.extra Q (Order.extra P h),of_decide_eq_true rfl⟩
  let R := andF (opair u.succ v.succ 0) (.mem 0 B.succ)
  have i := Order.added R (Q :: P :: Γ)
  have t := movePair (u:=u.succ) (v:=v.succ) (z:=0) (s.map (comp a i))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    z.opened.left.pf z.opened.right.pf
  have l := z.elim (p:=entry B' u v) (done t) (of_decide_eq_true rfl)
  exact pad ((l.inlineProof (Order.extra P hv)).inlineProof hu) (by omega)

theorem Scope.edgeLater (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (hu : Pf Γ (.mem u C) 512) (hv : Pf Γ (.mem v C) 512)
    (h : Pf Γ (entry B u v) (2^245)) :
    Pf Γ (entry B' u v) (2^246) :=
  pad (s.edgeAt hu hv h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
