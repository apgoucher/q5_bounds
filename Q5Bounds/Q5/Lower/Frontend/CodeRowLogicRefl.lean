import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

/-! # Tag 26 from the term totality separation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad carry)
open SetArithmetic (rename)
open Children (up bindSlots)
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W : Fin n} {f : Fin 17 → Fin n}

theorem reflexivity (h : Read Γ X Y Z W (Pattern.logical 26) (f 10))
    (e : Force.extend f seeded Γ) (paid : Order.closed n Term.law ∈ Γ) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^235) := by
  obtain ⟨_,_,nx,_⟩ := Refl.parse h
  exact Refl.fromTotal h e (Term.totality (lookupBase.map e) (decoderGround.map e)
    paid (Refl.terms e) (carry e liveAssignment) (pad nx (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
