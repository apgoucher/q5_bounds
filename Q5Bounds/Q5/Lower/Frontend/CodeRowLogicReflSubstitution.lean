import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefl
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatrix
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflTransfer

/-! # Substitution at the term and formula addresses of tag 25 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad carry)
open SetArithmetic (rename)
open Children (up bindSlots)
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W : Fin n} {f : Fin 17 → Fin n}
    {ps : List (HF.Formula 5)}

theorem substitution (ht : Term.test ∈ ps) (run : Equal.Transfer ps)
    (e : Force.extend f seeded Γ) (paid : Paid Γ ps)
    (test : Tester MatrixEval.RejectPath.Inst.bad Γ f) (tag : Pf Γ (numeralF (f 5) 25) 0)
    (h : Read Γ X Y Z W (Pattern.logical 25) (f 10)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 5))) (2^235) := by
  obtain ⟨_,_,_,⟨_,_,nx,_⟩,_⟩ := Equal.parse h
  have t := Equal.Transfer.truth run e paid test tag h
  have u := Term.totality (lookupBase.map e) (decoderGround.map e) (paid.tests _ ht)
    (Refl.terms e) (σ:=f 9) (carry e liveAssignment) (pad nx (by decide))
  exact Equal.fromTotal (X:=X) e t u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
