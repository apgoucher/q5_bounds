import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite
import Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision

/-! # Reuse one decision proof at every renamed condition and name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open private Line.rename_ex Line.rename_number Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Atoms.extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {m n : Nat} {Ω : List (HF.Formula 1)}

private theorem mapSelection (f : Fin n → Fin m) (w : Site n) (p x t y a : Fin n) :
    rename f (selection w p x t y a) = selection (w.map f) (f p) (f x) (f t) (f y) (f a) := by
  simp only [selection,Line.rename_and,Line.rename_number,checkAt,Line.rename_comp,
    SetArithmetic.three_map,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]
  rfl

theorem mapDecision (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (decisionLaw w p x) = decisionLaw (w.map f) (f p) (f x) := by
  rw [decisionLaw,rename,rename,rename,tr,Line.Ground.renameTranslate,decision,
    Line.rename_ex,Line.rename_ex,Line.rename_ex,mapSelection]
  rfl

/-- The formula concerns a single name. It has no index for the
arithmetic matrix, and no parameter for a remaining proof length. -/
def DecisionInput (Ω : List (HF.Formula 1)) : Prop :=
  Pf (Atoms.context Ω) (decisionLaw Atoms.site 0 2) (2^248)

theorem DecisionInput.expand (h : DecisionInput Ω) :
    Decisions (atSite Ω) progressSite := by
  intro m Δ f i p x
  have a := carry (Atoms.extension i p p x x) h
  rw [mapDecision] at a
  exact a

end Q5Bounds.Frontend.SetProof.Force
end
