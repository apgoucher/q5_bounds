import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacuous
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFromPattern

/-! # Reading the repeated slots of a vacuity test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {ps : List (HF.Formula 5)} {q : HF.Formula 10}

private theorem PatternCase.vacRun (body : PatternCase ps q (Vac.pattern j) j)
    (hf : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) j) 0)
    (deny : Pf Γ ((rename (f ∘ Children.up 7) q).imp .bot) 0) :
    Vac.Case Γ f j (2^237) := by
  intro m Δ g e L Z l D M c _ _ _ matched sm
  have h := carry e deny
  rw [rename,rename,Line.rename_comp] at h
  exact PatternCase.opened body (f:=g ∘ f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
    (Force.comp hf e) (paid.map e) (test.map e) (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) h (pad matched (by decide)) sm

theorem fromVacPattern (scan : Shared) {q : HF.Formula 10} (sm : depth q ≤ 2000)
    {j : Nat} (hj : j = 22 ∨ j = 24) (body : PatternCase ps q (Vac.pattern j) j) :
    Pf (numeralF 5 j :: tableOf (laws ps)) (Recognize.move q) (2^243) := by
  refine closePattern sm ?_
  intro n Γ f e payment test tag no
  exact Vac.eliminate scan e hj tag (PatternCase.vacRun body e payment test tag no)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
