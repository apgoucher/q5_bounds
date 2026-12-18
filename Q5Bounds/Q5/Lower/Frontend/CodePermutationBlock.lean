import Q5Bounds.Q5.Lower.Frontend.CodePermutationStep

/-! # Opening the four and six existential witnesses in the member predicates -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

theorem openFour {A : HF.Formula (n+4)} (h : Pf Γ (ex (ex (ex (ex A)))) d)
    (ha : depth A ≤ 2000) (hq : depth Q ≤ 2000)
    (body : ∀ {Δ : List (HF.Formula (n+4))}, Force.extend up4 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up4 Q) e) :
    Pf Γ Q (max d e+192) := by
  refine pad (openPair (Q:=Q) h (by rw [depth_ex,depth_ex]; omega)
    (hq.trans (by decide)) (e:=e+96) ?_) (by omega)
  intro Θ i p
  refine pad (openPair (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Ξ j b
  rw [Line.rename_comp]
  exact body (comp i j) b

theorem openSix {A : HF.Formula (n+6)} (h : Pf Γ (ex (ex (ex (ex (ex (ex A)))))) d)
    (ha : depth A ≤ 1000) (hq : depth Q ≤ 1000)
    (body : ∀ {Δ : List (HF.Formula (n+6))}, Force.extend up6 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up6 Q) e) :
    Pf Γ Q (max d e+288) := by
  refine pad (openPair (Q:=Q) h (by simp only [depth_ex]; omega)
    (hq.trans (by decide)) (e:=e+192) ?_) (by omega)
  intro Θ i p
  refine pad (openFour (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Ξ j b
  rw [Line.rename_comp]
  exact body (comp i j) b
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
