import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly
import Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge

/-! # Sections at a common boundary agree in the quotient
The literal members agree pointwise. Each serves as its own representative
on the other side. The extension lemma combines these two inclusions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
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
  {a c t : Idx F}

open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem column (x y c : Idx F)
    (u : Deduction Γ (sectionAt x c) 16000 500)
    (v : Deduction Γ (sectionAt y c) 16000 500)
    (diagonal : Deduction (liftHyps .raw Γ) (ep .here .here) 16000 14000) :
    Deduction Γ (col x y) 16000 14010 := by
  let P := lit (.here : Idx (.raw :: F)) (up x)
  have p : Deduction (P :: liftHyps .raw Γ) P 0 0 := .hyp .here
  unfold sectionAt at u v
  have a := fwd ((Local.Owner.opened u).weaken P)
  have b := ((Local.Owner.opened v).weaken P).backward
  have w : Deduction (P :: liftHyps .raw Γ) (lit .here (up y)) 16000 14001 :=
    (b.mp (a.mp p)).enlarge (by
      have low (x y : Idx (.raw :: F)) : formulaRank (lower x y) = 0 := rfl
      simp only [formulaRank,Graph.litRank,guardRank,low]; decide) (by decide)
  apply (Quot.put w (diagonal.weaken _)).intro.allI.enlarge _ (by decide)
  have r := memRank (.here : Idx (.raw :: F)) (up y)
  simp only [P,formulaRank,Graph.litRank]; omega

theorem agree (x y c : Idx F) (pairs : Merge.pairs Γ 141)
    (len : F.length ≤ 99) (short : Γ.length ≤ 98)
    (u : Deduction Γ (sectionAt x c) 16000 500)
    (v : Deduction Γ (sectionAt y c) 16000 500) :
    Deduction Γ (ep x y) 16000 14012 := by
  have diag := Diagonal.reflexive .here (by simp only [List.length_cons]; omega)
    (Γ:=liftHyps .raw Γ) (by simp only [liftHyps,List.length_map]; omega)
    ((Compose.liftPairs .raw pairs).enlarge le_rfl (by decide))
  have m := Merge.byColumns x y pairs (by omega) short
  exact ((m.mp (column x y c u v diag)).mp (column y x c v u diag)).enlarge
    (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
