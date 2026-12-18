import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionBase

/-! # Comparing two stored entries at the same source

The two literal sources may differ. First identify them using the
common guarded source, then apply the equality test on actual edges.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private rawParts grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

private theorem sourceLive (h : Moves Γ g a d) (hd : d ≤ 100)
    (r : D Γ (raw g a x y u v) 30000) : H Γ u 30100 := by
  have m : D Γ (lit u a) 30001 := by
    apply r.left.enlarge _ le_rfl
    have k := rankRaw g a x y u v
    unfold raw at k
    rw [formulaRank,litRank]; unfold K; omega
  have c := h.c
  unfold children at c
  apply ((c.allE (nm u)).mp m).enlarge (of_decide_eq_true rfl)
  omega

theorem sameSource (h : Moves Γ g a d) (hd : d ≤ 100)
    (hx : H Γ x 30000) (hy : H Γ y 30000) (hz : H Γ z 30000)
    (r : D Γ (raw g a x y u v) 30000) (s : D Γ (raw g a x z w t) 30000) :
    D Γ (ep y z) 31000 := by
  obtain ⟨i,hv,exu,eyv⟩ := rawParts r
  obtain ⟨j,ht,exw,ezt⟩ := rawParts s
  have hu := sourceLive h hd r
  have hw := sourceLive h hd s
  have eux := reverseEq (d:=30100) h.l (by omega) (grow hx) hu exu
  have euw := chainEq (d:=30200) h.l (by omega) (grow hu) (grow hx) (grow hw)
    (grow eux) (grow exw)

  have m := (((Edge.atEdges h.s u v w t).mp i).mp j)
  have evt : D Γ (ep v t) 30300 := by
    apply ((fwd m).mp euw).enlarge _ (by omega)
    have p := epRank u w
    have q := epRank v t
    simp only [formulaRank,K]; omega
  have eyt := chainEq (d:=30300) h.l (by omega) (grow hy) (grow hv)
    (grow ht) (grow eyv) evt
  have etz := reverseEq (d:=30100) h.l (by omega) (grow hz) ht ezt
  exact grow (chainEq (d:=30400) h.l (by omega) (grow hy) (grow ht) (grow hz)
    (grow eyt) (grow etz))

theorem againstRow (h : Moves Γ g a d) (hd : d ≤ 96)
    (hx : H Γ x 29000) (hy : H Γ y 29000) (hz : H Γ z 29000)
    (r : D Γ (raw g a x y u v) 29000) (s : D Γ (stored g a x z) 50100) :
    D Γ (ep y z) 50108 := by
  refine useRow (P:=ep y z) (e:=31000) s ((epRank ..).trans (by decide)) ?_
  have j := inRow r g a x z
  simp only [Compose.weaken,rRaw] at j
  simp only [Compose.weaken,rEp]
  exact sameSource (x:=twice x) (y:=twice y) (z:=twice z) (u:=twice u) (v:=twice v) (w:=xSlot F) (t:=.here)
    (h.inRow x z) (by omega) (grow (inRow hx g a x z)) (grow (inRow hy g a x z))
    (grow (inRow hz g a x z)) (grow j) ((Deduction.hyp .here).enlarge (by decide) (by decide))

theorem storedFunctional (h : Moves Γ g a d) (hd : d ≤ 92)
    (hx : H Γ x 28000) (hy : H Γ y 28000) (hz : H Γ z 28000)
    (r : D Γ (stored g a x y) 50050) (s : D Γ (stored g a x z) 50050) :
    D Γ (ep y z) 50116 := by
  refine useRow (P:=ep y z) (e:=50108) r ((epRank ..).trans (by decide)) ?_
  have j := inRow s g a x y
  simp only [Compose.weaken,rStored] at j
  simp only [Compose.weaken,rEp]
  exact againstRow (x:=twice x) (y:=twice y) (z:=twice z) (u:=xSlot F) (v:=.here)
    (h.inRow x y) (by omega) (grow (inRow hx g a x y)) (grow (inRow hy g a x y))
    (grow (inRow hz g a x y)) ((Deduction.hyp .here).enlarge (by decide) (by decide)) (grow j)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
