import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapFrame

/-! # Eliminating the names of the critical segment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private structure Known (Γ : Assumptions F) (P : Form F) (d : Nat) : Prop where
  pf : D Γ P d
  price : formulaRank P ≤ 4000

variable {P Q : Form F}

private theorem Known.left (t : Known Γ (P.conj Q) d) : Known Γ P (d+1) := by
  have s := t.price
  rw [formulaRank] at s
  exact ⟨t.pf.left.enlarge (by simp only [formulaRank,K]; omega) le_rfl,by omega⟩

private theorem Known.right (t : Known Γ (P.conj Q) d) : Known Γ Q (d+1) := by
  have s := t.price
  rw [formulaRank] at s
  exact ⟨t.pf.right.enlarge (by simp only [formulaRank,K]; omega) le_rfl,by omega⟩

private theorem Known.atHeight (t : Known Γ P d) (e : d ≤ h) : D Γ P h :=
  t.pf.enlarge le_rfl e

theorem Prior.eliminate (s : Prior Γ E R d)
    (t : D Γ (description E W R κ l L) 0) :
    D Γ (result E) (d+1510) := by
  have x := Known.mk t (priceDescription ..)
  unfold description at x
  have y := x.left
  have z := x.right.left
  have u := x.right.right
  have a : Input Γ E W R κ l L (d+10) := by
    refine ⟨?_,s.domain.enlarge le_rfl (by omega),s.inside.enlarge le_rfl (by omega),
      z.left.atHeight (by omega),z.right.left.atHeight (by omega),
      z.right.right.left.atHeight (by omega),z.right.right.right.atHeight (by omega),
      u.left.atHeight (by omega),u.right.left.atHeight (by omega),
      u.right.right.left.atHeight (by omega),u.right.right.right.left.atHeight (by omega),
      u.right.right.right.right.atHeight (by omega)⟩
    exact Fin.cases (s.graph.enlarge le_rfl (by omega)) <|
      Fin.cases (y.left.atHeight (by omega)) <|
      Fin.cases (s.region.enlarge le_rfl (by omega)) <|
      Fin.cases (y.right.left.atHeight (by omega)) <|
      Fin.cases (y.right.right.left.atHeight (by omega)) <|
      Fin.cases (y.right.right.right.atHeight (by omega)) fun i => i.elim0
  exact a.heightsOf (s.tests.pad (by omega))

theorem Prior.useNames (s : Prior Γ E R d) (h : D Γ (fourNames E R) k) :
    D Γ (result E) (max d k + 1550) := by
  have sz := priceNames E R
  unfold fourNames at sz h
  refine (s.obtainName (k:=d+1530) sz h ?_).enlarge le_rfl (by omega)
  intro a h₁
  rw [formulaRank_ex] at sz
  unfold threeNames at h₁
  refine (a.obtainName (k:=d+1526) ((le_max_right ..).trans sz) h₁ ?_).enlarge le_rfl (by omega)
  intro b h₂
  unfold threeNames at sz
  rw [formulaRank_ex] at sz
  unfold twoNames at h₂
  refine (b.obtainName (k:=d+1522) ((le_max_right ..).trans ((le_max_right ..).trans sz))
    h₂ ?_).enlarge le_rfl (by omega)
  intro c h₃
  unfold twoNames at sz
  rw [formulaRank_ex] at sz
  unfold lastName at h₃
  refine (c.obtainName (k:=d+1518)
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans sz)))
    h₃ ?_).enlarge le_rfl (by omega)
  intro t h₄
  exact t.eliminate h₄

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
