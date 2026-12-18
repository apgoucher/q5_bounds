import Q5Bounds.Q5.Lower.Frontend.CodeGreatest

/-! # From positive occurrences to a deduction of monotonicity

Check G syntactically, while it is still a formal variable. The
deduction can subsequently be specialised even at coinciding slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

def check : {r : Nat} → Bool → Fin r → HF.Formula r → Bool
  | _, _, _, .bot => true
  | _, _, i, .eq x y => x != i && y != i
  | _, b, i, .mem x y => x != i && (y != i || b)
  | _, b, i, .imp p q => check (!b) i p && check b i q
  | _, b, i, .all p => check b i.succ p

def toward (b : Bool) (x y : Fin n) :=
  if b then sub x y else sub y x

private theorem unchanged (p : HF.Formula n) (u : depth p = 0) :
    Pf Γ (p.imp p) 8 := by
  have h : Pf (p :: Γ) p 0 := get List.mem_cons_self
  apply h.impI.enlarge _ (by decide)
  simp only [price,K,depth,u]; omega

theorem transfer {r : Nat} {p : HF.Formula r} {i : Fin r} {b : Bool}
    (s : depth p ≤ 990) (h : check b i p = true) (f g : Fin r → Fin n)
    (same : ∀ j, j ≠ i → f j = g j)
    (inc : Pf Γ (toward b (f i) (g i)) 0) :
    Pf Γ ((rename f p).imp (rename g p)) (8 * depth p + 8) := by
  induction p generalizing n b with
  | bot => exact unchanged .bot rfl
  | eq x y =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1,same y h.2]
    exact unchanged _ rfl
  | mem x y =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rw [rename,rename,same x h.1]
    by_cases e : y = i
    · subst y
      have hb := h.2.resolve_left (by simp)
      subst b
      exact pad (subAt inc (g x)) (by rw [depth]; decide)
    · rw [same y e]
      exact unchanged _ rfl
  | imp p q hp hq =>
    rw [depth] at s ⊢
    rw [check,Bool.and_eq_true] at h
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
    rw [check] at h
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

theorem atStep (s : depth P ≤ 990) (h : check true 1 P = true)
    (inc : Pf Γ (sub G H) 0) (σ : Fin k → Fin n) (M x : Fin n) :
    Pf Γ ((step P σ M G x).imp (step P σ M H x)) (8 * depth P + 80) := by
  let f : Fin (k+2) → Fin n := Fin.cases x (Fin.cases G σ)
  let g : Fin (k+2) → Fin n := Fin.cases x (Fin.cases H σ)
  have e : ∀ j, j ≠ 1 → f j = g j := by
    refine Fin.cases (fun _ => rfl) (Fin.cases ?_ (fun _ _ => rfl))
    exact fun a => False.elim (a rfl)
  have a := transfer s h f g e inc
  have cap (U : Fin n) : price (step P σ M U x) ≤ K := by
    rw [price,depStep]; unfold K; omega
  let A := step P σ M G x
  have p : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have u := ap (Order.extra A a) (p.right (cap G))
  have t := (p.left (cap G)).andI u (cap H)
  apply t.impI.enlarge _ (by omega)
  simp only [A,price,K,step,depth_and,depth,depth_rename,g]; omega

theorem monotonicity (s : depth P ≤ 990) (h : check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (monotone P σ M) (8 * depth P + 96) := by
  let A := sub (1 : Fin (n+2)) 0
  let Δ := A :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have a : Pf Δ A 0 := get List.mem_cons_self
  have b := a.subst Fin.succ
  unfold A at b
  rw [renSub] at b
  have u := atStep s h b (lift (lift (lift σ))) M.succ.succ.succ 0
  unfold Δ A at u
  apply u.allI.impI.allI.allI.enlarge _ (by omega)
  simp only [price,K,sub,depth,depStep]; omega

/-- A successful syntactic test discharges the entire monotonicity premise. -/
theorem ofPositive (a : k ≤ 8) (s : depth P ≤ 990) (h : check true 1 P = true)
    (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope P)) ∈ Γ)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (existsGreatest P σ M) (8 * depth P + 426) :=
  derive a s lo hi (monotonicity s h σ M)
end Q5Bounds.Frontend.SetProof.Greatest
end
