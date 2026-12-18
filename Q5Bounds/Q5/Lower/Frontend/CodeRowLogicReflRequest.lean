import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReport
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflTransfer

/-! # Successful substitution requests shared by the logical axioms

A request records just the data for a positive test at any sufficiently
large search bound. A bound may be chosen after the derivation has been
transported. Term requests replace the substituend by zero, so that the
test checks that the term has no unbound occurrences.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)

structure Query (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (k : Nat) (t x y : Fin n) : Prop where
  large : k ≤ 1
  tag : ∃ j, k ≤ j ∧ j ≤ 31 ∧ Pf Γ (numeralF (f 5) j) 0
  ask : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L O l D M c o,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (number o) 0 →
    AddSeed.Pf Δ (numeralF o k) 0 → Small Δ L o (2^230) →
    ∃ a b z w, Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b z w ∧
      Fits Δ (queryStage.view (querySlots (g ∘ f) L O l D M c
        (if k = 0 then o else g t) o (g x) (g y) a b z w) Inst.ask) (2^231)

theorem Query.map {j : Nat} (h : Query Γ f j t x y) (e : Force.extend g Γ Δ) :
    Query Δ (g ∘ f) j (g t) (g x) (g y) := by
  obtain ⟨j',lo,hi,tag⟩ := h.tag
  have named := mapLit e tag
  exact ⟨h.large,⟨j',lo,hi,named⟩, fun i => h.ask (Force.comp e i)⟩

def transferCost := 2^232 + 2^231

/-- Use the two certified queries at a single extended stack. -/
def Substitute (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester Inst.bad Γ f →
    ∀ t x y v τ, Query Γ f 0 t t t → Query Γ f 1 t x y →
    Pf Γ (number t) 512 → Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ (tripleF (f (site 4)) t (f 9) v) 0 →
    Pf Γ (.mem v (f (site 2))) 0 → Pf Γ (ordered v (f 9) τ) 24 →
    Pf Γ (.mem τ (f (site 2))) 24 →
    Pf Γ ((sat (f (site 2)) (f (site 3)) x τ).imp
      (sat (f (site 2)) (f (site 3)) y (f 9))) transferCost ∧
    Pf Γ ((sat (f (site 2)) (f (site 3)) y (f 9)).imp
      (sat (f (site 2)) (f (site 3)) x τ)) transferCost

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
