import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild

/-! # Rebuilding the two inference alternatives using the same witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Children (appCase shiftCase active)

def twoChildren (s : Fin 6 → Fin n) (a σ v : Fin n) :=
  bindSlots 4 (mpFacts (up 4 ∘ s) (up 4 a) (up 4 σ) (up 4 v) 3 2 1 0)

def oneChild (s : Fin 6 → Fin n) (a σ u v : Fin n) :=
  bindSlots 3 (shiftFacts (up 3 ∘ s) (up 3 a) (up 3 σ) (up 3 u) (up 3 v) 2 1 0)

theorem appMap (s : Fin 6 → Fin n) (a σ u v : Fin n) :
    Converts s σ u v (twoChildren s a σ v) (appCase s a σ) 962 648 := by
  unfold twoChildren appCase
  simp only [bindSlots]
  refine Converts.bind (b:=959) (d:=588) ?_ (by decide)
  refine Converts.bind (b:=956) (d:=528) ?_ (by decide)
  refine Converts.bind (b:=953) (d:=468) ?_ (by decide)
  refine Converts.bind (b:=950) (d:=408) ?_ (by decide)
  exact mpAt _ _ _ _ _ 3 2 1 0

theorem shiftMap (s : Fin 6 → Fin n) (a σ u v : Fin n) :
    Converts s σ u v (oneChild s a σ u v) (shiftCase s a σ) 959 540 := by
  unfold oneChild shiftCase
  simp only [bindSlots]
  refine Converts.bind (b:=956) (d:=480) ?_ (by decide)
  refine Converts.bind (b:=953) (d:=420) ?_ (by decide)
  refine Converts.bind (b:=950) (d:=360) ?_ (by decide)
  exact shiftAt _ _ _ _ _ 2 1 0

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem moveApp (ρ : Fin n → Fin m) (s : Fin 6 → Fin n) (a σ : Fin n) :
    rename ρ (appCase s a σ) = appCase (ρ ∘ s) (ρ a) (ρ σ) := by
  simp only [appCase,Line.rename_ex,Children.appBody,Line.rename_and,rename,
    Children.active,Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

theorem moveShift (ρ : Fin n → Fin m) (s : Fin 6 → Fin n) (a σ : Fin n) :
    rename ρ (shiftCase s a σ) = shiftCase (ρ ∘ s) (ρ a) (ρ σ) := by
  simp only [shiftCase,Line.rename_ex,Children.shiftBody,Line.rename_and,rename,
    Children.active,Children.answer,Line.rename_comp,Decoder.four_map]
  rfl

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
