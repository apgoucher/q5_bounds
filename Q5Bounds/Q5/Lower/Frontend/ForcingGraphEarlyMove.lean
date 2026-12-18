import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly

/-! # Transport of a raw section under two edges
The result of the first edge need not be the designated representative
of the next level. Transport proves its defining law, which suffices for
quotient equality. -/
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

open private TestScope.move from Q5Bounds.Q5.Lower.Frontend.ForcingAmbientScope
open private Local.substAll from Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
open GraphKit (Two levelPattern)
open GraphSetup (names)

private def args (x y : Idx F) : Actual Two F :=
  VariableSubstitution.cons (nm x) (VariableSubstitution.cons (nm y) VariableSubstitution.empty)

private theorem typed (x y : Idx F) :
    inst levelPattern (args x y) = sectionAt x y := by
  erw [levelPattern,Local.substAll]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  let t : Actual (.raw :: Two) (.raw :: F) :=
    VariableSubstitution.liftFree (σ := language) Kind.raw (args x y)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl (subst_guard top t))

theorem carrySection {ι : VariableRenaming names F} {x y s t : Idx F}
    (h : TestScope Γ ι (118 + d)) (hd : d ≤ 2)
    (first : Deduction Γ (edge (.fvar (ι .here)) (nm x) (nm y)) 5961 200)
    (second : Deduction Γ (edge (.fvar (ι .here)) (nm s) (nm t)) 5961 200)
    (law : Deduction Γ (sectionAt x s) 16000 200) :
    Deduction Γ (sectionAt y t) 16000 500 := by
  have step := TestScope.move h (r:=5961) (h:=200) (P:=levelPattern)
    (closed := fun i => by cases i with | there j => cases j with | there k => cases k)
    (Local.inLevel (.tail _ (.head _))) (args x s) (args y t)
    (fun i => by cases i with | there j => cases j with | there k => cases k)
  have all : ∀ i : Variable Two .raw,
      Deduction Γ (edge (.fvar (ι .here)) (args x s i) (args y t i)) 5961 200 := by
    intro i
    cases i with
    | here => exact first
    | there j => cases j with
      | here => exact second
      | there k => cases k
  have m := step all
  rw [typed,typed] at m
  apply ((fwd m).mp law).enlarge _ (by
    change max 200 (max (118 + d + 2 * 4 + 1) 200 + 2 + 1) + 1 ≤ 500
    omega)
  have low (x y : Idx (.raw :: F)) : formulaRank (lower x y) = 0 := rfl
  simp only [sectionAt,formulaRank_all,formulaRank,Graph.litRank,guardRank,low]; decide

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
