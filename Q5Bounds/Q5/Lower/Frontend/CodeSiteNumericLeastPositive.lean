import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastBase
import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPositive

/-! # The positivity check in the numerical decoder's proof budget

This is the proof of Greatest.transfer instantiated at Strong.K.
The larger formula bound permits the full expression graph of the
emission operator. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open Greatest (check toward lift renSub)

private theorem unchanged (p : HF.Formula n) (u : depth p = 0) :
    Pf Γ (p.imp p) 8 := by
  have h : Pf (p :: Γ) p 0 := get List.mem_cons_self
  apply h.impI.enlarge _ (by decide)
  simp only [price,K,depth,u]; omega

private theorem transfer {r : Nat} {p : HF.Formula r} {i : Fin r} {b : Bool}
    (s : depth p ≤ 2^230) (h : Greatest.check b i p = true) (f g : Fin r → Fin n)
    (same : ∀ j, j ≠ i → f j = g j)
    (inc : Pf Γ (toward b (f i) (g i)) 0) :
    Pf Γ ((rename f p).imp (rename g p)) (8 * depth p + 8) := by
  induction p generalizing n b with
  | bot => exact unchanged .bot rfl
  | eq x y =>
    simp only [Greatest.check,Bool.and_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1,same y h.2]
    exact unchanged _ rfl
  | mem x y =>
    simp only [Greatest.check,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1]
    by_cases e : y = i
    · subst y
      have hb := h.2.resolve_left (by simp)
      subst b
      exact (inc.allE (g x)).enlarge (of_decide_eq_true rfl) (by rw [depth]; decide)
    · rw [same y e]
      exact unchanged _ rfl
  | imp p q hp hq =>
    rw [depth] at s ⊢
    rw [Greatest.check,Bool.and_eq_true] at h
    have a := hp (by omega) h.1 g f (fun j e => (same j e).symm)
      (by cases b <;> exact inc)
    have z := hq (by omega) h.2 f g same inc
    let A := (rename f p).imp (rename f q)
    let B := rename g p
    let Δ := B :: A :: Γ
    have x : Pf Δ A 0 := get (.tail _ List.mem_cons_self)
    have y : Pf Δ B 0 := get List.mem_cons_self
    have inc' : ∀ u ∈ Γ, u ∈ Δ := fun _ hu => .tail _ (.tail _ hu)
    have v := ap (z.weaken inc') (ap x (ap (a.weaken inc') y))
    unfold Δ B A at v
    apply v.impI.impI.enlarge _ (by omega)
    simp only [price,K,depth,depth_rename]; omega
  | @all r p ih =>
    rw [depth] at s ⊢
    rw [Greatest.check] at h
    let f' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift f)
    let g' : Fin (r+1) → Fin (n+1) := Fin.cases 0 (lift g)
    have e : ∀ j, j ≠ i.succ → f' j = g' j := by
      refine Fin.cases (fun _ => rfl) ?_
      intro j a
      exact congrArg Fin.succ (same j (fun k => a (congrArg Fin.succ k)))
    let A := (rename f p.all)
    have u : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have cap : price A ≤ K := by unfold A; rw [price,depth_rename,depth]; unfold K; omega
    have w := (inc.weaken (Θ:=A :: Γ) (fun _ hu => .tail _ hu)).subst Fin.succ
    have v := ih (by omega) h f' g' e (Γ:=(A :: Γ).map (rename Fin.succ))
      (by cases b <;> simp only [toward,↓reduceIte,Bool.false_eq_true,renSub] at w ⊢ <;> exact w)
    have t := ap v (u.fresh.enlarge (max_le le_rfl cap) le_rfl)
    apply t.allI.impI.enlarge _ (by omega)
    simp only [A,price,K,depth,depth_rename]; omega

theorem ofPositive (sz : depth O ≤ 2^230) (h : Greatest.check true 1 O = true) :
    Monotone Γ O U a b := by
  intro m Δ f j X Y i sub old
  let l : Fin 5 → Fin m := Fin.cases i (four X (f U) (f a) (f b))
  let r : Fin 5 → Fin m := Fin.cases i (four Y (f U) (f a) (f b))
  have same : ∀ k, k ≠ 1 → l k = r k := by
    refine Fin.cases (fun _ => rfl) (Fin.cases ?_ (fun _ _ => rfl))
    exact fun a => False.elim (a rfl)
  have t := transfer sz h l r same sub
  exact pad (ap t old) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
