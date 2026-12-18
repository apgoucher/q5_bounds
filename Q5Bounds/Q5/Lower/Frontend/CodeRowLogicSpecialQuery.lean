import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialForm
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecial

/-! # Discharging both requests for the two quantifier rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

theorem termQuery (hj : j = 20 ∨ j = 23) (tag : Pf Γ (numeralF (f 5) j) 0) :
    Query Γ f 0 (f 4) (f 4) (f 4) := by
  refine ⟨by decide, ⟨j,by omega,by omega,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o r line _ no lit so
  have su := smallOf A r.nl line.payload.arithmetic r.payload (by decide)
  exact ⟨o,o,o,o,⟨so,so,su,su,so,so,so,so⟩,
    askTerm (f:=g ∘ f) A hj (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) line.label line.payload no lit⟩

theorem formQuery (hj : j = 20 ∨ j = 23) (tag : Pf Γ (numeralF (f 5) j) 0)
    (shape : Request Γ j (f 10) x y) :
    Query Γ f 1 (f 4) x y := by
  refine ⟨by decide, ⟨j,by omega,by omega,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o b line head no lit so
  obtain ⟨t,r,l',u,h⟩ := shape
  have tag' := DecoderArithmetic.Values.carry e h.tag
  have bin' := DecoderArithmetic.Values.carry e h.binder
  have s : Spine Δ j (g (f 10)) (g x) (g y) (g t) (g r) (g l') (g u) := by
    rw [Line.rename_num] at tag' bin'
    refine ⟨h.outer.map e,tag',?_,h.inner.map e,bin'⟩
    have r := h.mid.map e
    by_cases h : j = 20 <;> simp only [h,↓reduceIte] at r ⊢ <;> exact r
  have bound := (head.below A b.nl line.head.arithmetic b.head).2
  have sy := s.bounds A b.nl head.right bound
  have su := smallOf A b.nl line.payload.arithmetic b.payload (by decide)
  exact ⟨o,o,o,o,⟨su,so,sy.1,sy.2,so,so,so,so⟩,
    askForm (f:=g ∘ f) A hj (MP.Tag.mapLit (f:=g) (x:=f 5) e tag) line.label line.payload head.right no lit s⟩

variable {ps : List (HF.Formula 5)}

theorem fromSubstitute (run : Substitute ps) (hj : j = 20 ∨ j = 23) : Transfer ps j := by
  intro n Γ f e paid test tag x y v τ h val hv pair hτ
  have a := termQuery (f:=f) hj tag
  rcases hj with rfl|rfl
  · have b := formQuery (f:=f) (.inl rfl) tag h.allQuery
    obtain ⟨_,_,_,_,s⟩ := h.allQuery
    have k := run e paid test _ x y v τ a b (annotation e)
      (s.inner.right.enlarge (by decide) (by decide))
      (s.mid.right.enlarge (by decide) (by decide)) val hv pair hτ
    exact pad k.1 (by decide)
  · have b := formQuery (f:=f) (.inr rfl) tag h.someQuery
    obtain ⟨_,_,_,_,s⟩ := h.someQuery
    have k := run e paid test _ y x v τ a b (annotation e)
      (s.inner.right.enlarge (by decide) (by decide))
      (s.mid.left.enlarge (by decide) (by decide)) val hv pair hτ
    exact pad k.2 (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
