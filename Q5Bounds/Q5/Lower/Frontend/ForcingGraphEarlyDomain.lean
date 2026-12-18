import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyLive

/-! # The two levels are literal members of the graph's domain
Their guards come from accessibility introduction. Their smallness marks
are the ones supplied by the two reflections at r. -/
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

open Compose (atRaw rIff rConj)

theorem levelR : Deduction scope (sectionAt R r) 16000 200 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : Deduction Local.GraphDomain.scope
      (sectionAt .here (up initialR)) 100 10 := a.left.enlarge (by decide +kernel) (by decide)
  have c := (b.lift .raw).weaken (roster classKey .here)
  rw [Compose.weaken,rSection] at c
  have d := ((c.lift .raw).weaken first)
  rw [Compose.weaken,rSection] at d
  have e := (d.lift .raw).weaken second
  rw [Compose.weaken,rSection] at e
  exact e.enlarge (by decide) (by decide)

theorem liveR : H scope R 200 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : H Local.GraphDomain.scope .here 10 :=
    a.right.left.enlarge (of_decide_eq_true rfl) (by decide)
  have c := (b.lift .raw).weaken (roster classKey .here)
  exact ((((c.lift .raw).weaken first).lift .raw).weaken second).enlarge le_rfl (by decide)

private theorem inR {x y : Idx env} (s : D scope (located x y r) 4) (h : H scope x 200) :
    D scope (lit x R) 300 := by
  have a := levelR
  unfold sectionAt at a
  have b := a.allE (nm x)
  rw [atRaw,rIff,rConj] at b
  have c : Deduction scope ((lower x r).conj (guard (nm x))) K 220 := by
    apply (s.left.andI h).enlarge _ (by decide)
    have low : formulaRank (lower x r) = 0 := rfl
    have low' : formulaRank (lower (.here : Idx (.raw :: env)) (up y)) = 0 := rfl
    simp only [sectionAt,formulaRank_all,formulaRank,Graph.litRank,guardRank,low,low',K]
    decide
  have u : Deduction scope ((lit x R).iff ((lower x r).conj (guard (nm x)))) 16000 201 :=
    b.enlarge (by decide +kernel) le_rfl
  apply (u.backward.mp c).enlarge _ (by decide)
  have low : formulaRank (lower x r) = 0 := rfl
  simp only [formulaRank,Graph.litRank,guardRank,low,K]; decide

theorem litL : D scope (lit L R) 300 := inR firstHere liveL
theorem litW : D scope (lit W R) 300 := inR secondHere liveW

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
