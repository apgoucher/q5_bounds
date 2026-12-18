import Q5Bounds.Q5.Lower.Frontend.CodeRowPropBind
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropEquations
import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogical
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Reusing the witnesses for all eight verifier tests

Derive the signed tests with the addresses in scope. Reintroduce the
same witnesses in the same order before moving to the packet slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open MatrixEval.RejectPath
open Children (D cap bindSlots)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {t : Pattern → HF.Formula n}

private theorem liftOnce {x y : HF.Formula (n+1)}
    (hx : depth (ex x) ≤ 1000) (hy : depth (ex y) ≤ 1000)
    (a : ∀ {Δ : List (HF.Formula (n+1))}, D (x :: Δ) y d) :
    D (ex x :: Γ) (ex y) (d+60) := by
  have h : D (ex x :: Γ) (ex x) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have r := (a (Δ:=(ex x :: Γ).map (rename Fin.succ))).exFresh (eqnRoom hy)
  exact (h.exE (q:=ex y) r (by unfold price cap; omega)
    (by unfold price cap; omega)).enlarge le_rfl (by omega)

private theorem liftSlots (j : Nat) {x y : HF.Formula (n+j)}
    (hx : depth x + 3*j ≤ 1000) (hy : depth y + 3*j ≤ 1000)
    (a : ∀ {Δ : List (HF.Formula (n+j))}, D (x :: Δ) y d) :
    D (bindSlots j x :: Γ) (bindSlots j y) (d+60*j) := by
  induction j generalizing d with
  | zero => exact a
  | succ j ih =>
    rw [bindSlots,bindSlots,show d+60*(j+1) = d+60+60*j by omega]
    exact ih (by rw [depth_ex]; omega) (by rw [depth_ex]; omega)
      (liftOnce (by rw [depth_ex]; omega) (by rw [depth_ex]; omega) a)

def circuit (w : Layout) (i : Nat) :=
  bindSlots 12 (equations (atCode w i) (schema i))

theorem introCircuit (w : Layout) (i : Nat) (hi : i < 20) (σ : Fin 22 → Fin n)
    (h : D Γ (rename σ (equations (atCode w i) (schema i))) d) :
    D Γ (rename (σ ∘ Children.up 12) (circuit w i)) (d+144) := by
  have low : Small (atCode w i) := fun _ => Children.answerDepth ..
  have ht : (schema i).height ≤ 4 := (checked ⟨i,hi⟩).1
  have bound := eqnSize low (schema i)
  exact Children.introSlots (n:=10) 12 σ h (by omega)

theorem fromCircuit (w : Layout) {i : Nat} (hi : i < 20) :
    D [circuit w i] (test w i) 1356 := by
  have low : Small (atCode w i) := fun _ => Children.answerDepth ..
  have ht : (schema i).height ≤ 4 := (checked ⟨i,hi⟩).1
  refine liftSlots (n:=10) (d:=636) 12 ?_ ?_ ?_
  · have := eqnSize low (schema i)
    omega
  · have := tableDepth low (schema i) ht
    omega
  · intro Δ
    exact tableOfEquations (d:=0) low _ ht
      ((Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl)

theorem toTest {i : Nat} (hi : i < 20) {w : Layout}
    {Δ : List (HF.Formula 17)} (a : D Δ (Recognize.move (circuit w i)) (Recognize.budget-1356)) :
    D Δ (Recognize.move (test w i)) Recognize.budget := by
  refine ((fromCircuit w hi).supply (f:=Children.up 7) (e:=Recognize.budget-1356)
    (Δ:=Δ) le_rfl ?_).enlarge le_rfl (by decide)
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact a

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
