import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSolution
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow

/-! # Both fixed points at the original height

Every level U computed at the rank of L satisfies U ⊆ L. This one
inclusion suffices for fixedness. For a condition, use the level witness
in its diagonal row. For a check name, take any level at the same rank
and use the check induction there.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open GraphKit.Orders (regularF inLevelF dep_in relationF dep_relation)
open GraphKit.Premise (atIndex)
open Force (Pf pad get carry)
open Order.Compose (Hit done level renLevel renIn renReg small)
open Hierarchy.FirstHead
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l C B q t η U : Fin n}

private theorem fixedLevel (c : Initial.Core Γ E W R L Y κ l) (u : Pf Γ (level κ U) 0) :
    Pf Γ (CheckLow.fixed E U) 741 := by
  let i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have a := c.map i
  have h := carry i u
  rw [renLevel] at h
  have v := a.upper.backward (u:=U.succ) (x:=0) a.first h (get List.mem_cons_self)
  exact (done (a.point v)).imp.all (small (CheckLow.fixedDepth ..))

private theorem diagonallyLow (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (inLevelF q κ) 203 := by
  have a := Order.Compose.Joint.Ordinals.diagonalAt (s:=κ) s.carrier v
  have h := Hit.mk a (small (dep_relation ..))
  rw [relationF,Q5Bounds.Choice.SetForcing.StageTest.template] at h
  refine h.elim (e:=48) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (Order.Compose.unpack h.opened.right.pf).left.pf

theorem conditionFixedShort (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (entry E q q) 1024 := by
  have h := Hit.mk (diagonallyLow s v) (small (dep_in ..))
  let P := andF (level κ.succ 0) (.mem q.succ 0)
  change Hit Γ (ex P) 203 at h
  let j := Order.added P Γ
  have u := h.opened.left.pf
  have qU := h.opened.right.pf
  let i := Force.addContext (P::Γ.map (SetArithmetic.rename Fin.succ)) (level κ.succ 0)
  have g := fixedLevel ((c.map j).map i) (U:=0) (get List.mem_cons_self)
  have g' := (g.inlineProof u).allE q.succ
  have e : Pf _ ((HF.Formula.mem q.succ 0).imp (entry E.succ q.succ q.succ)) 767 :=
    g'.enlarge (of_decide_eq_true rfl) le_rfl
  refine pad (h.elim (p:=entry E q q) (e:=768) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [Decide.Graph.entryEq]
  exact done (Force.ap e qU)

theorem conditionFixed (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (v : Pf Γ (.mem q C) 0) :
    Pf Γ (entry E q q) (2^248) :=
  pad (conditionFixedShort c s v) (by decide)

theorem checkFixed (c : Initial.Core Γ E W R L Y κ l)
    (s : SiteAt Γ C B κ) (rules : GroundRules.Ready Γ CheckLow.rules)
    (ηκ : Pf Γ (.mem η κ) 72) (tag : Pf Γ (Force.checkAt t η) 120) :
    Pf Γ (entry E t t) (2^248) := by
  have h := c.upper.total κ
  have m := s.limit
  rw [atIndex,GraphKit.Orders.limitStage,Line.rename_and] at m
  have a : Pf Γ (regularF κ) 24 :=
    m.left (capGap (by rw [← Line.rename_and,GraphKit.depth_rename]; decide +kernel))
  let i := Order.added (level κ.succ 0) Γ
  have b := carry i a
  have u := carry i tag
  rw [renReg] at b
  rw [Decide.renCheck] at u
  have fixed := fixedLevel (c.map i) (U:=0) h.opened.pf
  have family := CheckLow.projected (rules.map i) (pad b (by decide))
    (pad h.opened.pf (by decide)) (pad fixed (by decide))
  have e := CheckLow.atCheck family (carry i ηκ) u
  refine pad (h.elim (p:=entry E t t) (e:=Force.T+4126) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [Decide.Graph.entryEq]
  exact done e

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
