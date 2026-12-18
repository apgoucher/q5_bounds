import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeProof

/-! # Transitivity of the class-coded equality pattern at the input -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {a b c : C F} {x y z : R F}

theorem liftPacket (s : Kind) (h : Deduction Γ (packet c x y) k d) :
    Deduction (liftHyps s Γ) (packet (.there c) (.there x) (.there y)) k (d+1) := by
  unfold packet at h
  have t := h.lift s
  rw [weaken,rConj,rSound,rEdge] at t
  exact t

private theorem viaClass (small : F.length ≤ 100) (short : Γ.length ≤ 100)
    (p : Pairs Γ 143)
    (f : Deduction Γ (packet a x y) 6000 178)
    (g : Deduction Γ (packet b y z) 6000 178) :
    Deduction Γ (ep x z) 16000 1610 := by
  let P := table (up a) (up b) .here
  let Δ := classLaw P :: liftHyps .cls Γ
  have r : formulaRank P ≤ 1000 := (tableRank _ _ _).le.trans (by decide)
  have l : Deduction Δ (law (.there a) (.there b) .here) 6000 187 := by
    rw [← lawAtClass]
    exact (Deduction.hyp .here).enlarge (by decide) (by decide)
  have m := newPacket ((liftPairs .cls p).weaken (classLaw P)) l
    ((liftPacket .cls f).weaken _) ((liftPacket .cls g).weaken _)
  exact (byClass (x:=x) (y:=z) P small short r m).enlarge le_rfl (by decide)

private theorem openRight (small : F.length ≤ 99) (short : Γ.length ≤ 99)
    (p : Pairs Γ 141)
    (f : Deduction Γ (packet a x y) 6000 176)
    (g : Deduction Γ (ep y z) 6000 176) :
    Deduction Γ (ep x z) 16000 1620 := by
  let q := packet .here (.there y) (.there z)
  let Δ := q :: liftHyps .cls Γ
  have h : Deduction Δ q 6000 178 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t : Deduction Δ ((ep x z).weakenFree Kind.cls) 16000 1610 := by
    rw [weaken,rEp]
    exact viaClass (Nat.succ_le_succ small)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ((liftPairs .cls p).weaken q) ((liftPacket .cls f).weaken q) h
  rw [epOpen] at g
  apply (g.exE (q := ep x z) t).enlarge
  · rw [packetRank]
    have := epRank x z
    omega
  · decide

private theorem openLeft (small : F.length ≤ 98) (short : Γ.length ≤ 98)
    (p : Pairs Γ 139)
    (f : Deduction Γ (ep x y) 6000 174)
    (g : Deduction Γ (ep y z) 6000 174) :
    Deduction Γ (ep x z) 16000 1630 := by
  let q := packet .here (.there x) (.there y)
  let Δ := q :: liftHyps .cls Γ
  have h : Deduction Δ q 6000 176 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t : Deduction Δ ((ep x z).weakenFree Kind.cls) 16000 1620 := by
    have r := g.lift .cls
    rw [weaken,rEp] at r ⊢
    exact openRight (Nat.succ_le_succ small)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ((liftPairs .cls p).weaken q) h (r.weaken q)
  rw [epOpen] at f
  apply (f.exE (q := ep x z) t).enlarge
  · rw [packetRank]
    have := epRank x z
    omega
  · decide

/-- Transitivity follows by comprehending all codes of pairs joined through
an intermediate variable in the two witness classes. -/
theorem transitive (x y z : R F) (small : F.length ≤ 98) (short : Γ.length ≤ 96)
    (p : Pairs Γ 137) : Deduction Γ (composition x y z) 16000 14000 := by
  let Δ := ep y z :: ep x y :: Γ
  have f : Deduction Δ (ep x y) 6000 174 :=
    (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have g : Deduction Δ (ep y z) 6000 174 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := openLeft small (by simp only [List.length_cons]; omega)
    ((p.weaken (ep x y)).weaken (ep y z)) f g
  apply t.intro.intro.enlarge
  · have := epRank x z
    have l := epRank x y
    have r := epRank y z
    simp only [formulaRank]
    omega
  · decide

end Compose

namespace Input
open Source.Forcing.Realize.Critical

theorem comp : Deduction (pick X A :: liftHyps .raw (inside context))
    (composition (.there Y) (.there X) .here) 16000 14000 := by
  refine Compose.transitive (Γ := pick X A :: liftHyps .raw (inside context))
    (.there Y) (.there X) .here (by decide) (by decide) ?_
  exact ((Compose.liftPairs .raw pairsInside).weaken _).enlarge le_rfl (by decide)

end Input

end Q5Bounds.Frontend.CodeInduction.Quot
end
