import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectKey

/-! # Equality of the seven arguments determining a row answer

A code projection costs less than one unit of 2^225. Equality of the
derived stack in the less-than test and of the smaller variable in
the tail test follow instead by functionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
variable {τ : Fin (1+p.width) → Fin n}

structure Match (p : Policy) (Γ : List (HF.Formula n)) (ρ τ : Fin (1+p.width) → Fin n) :
    Prop where
  base : Base Γ
  left : Input p Γ ρ
  right : Input p Γ τ
  shared : ρ (shiftSlots 1 p.width 0) = τ (shiftSlots 1 p.width 0)
  code : Pf Γ (.eq (ρ p.code) (τ p.code)) (2^229)
  stack : Pf Γ (.eq (ρ p.stack) (τ p.stack)) (2^229)
  value : Pf Γ (.eq (ρ p.out) (τ p.out)) (2^229)

namespace Match

abbrev Agree (_M : Match p Γ ρ τ) :=
  ∀ i : Fin 7, Pf Γ (.eq (ρ (p.role i)) (τ (p.role i))) (2^234)

theorem finish (M : Match p Γ ρ τ)
    (x : Pf Γ (.eq (ρ (p.role 1)) (τ (p.role 1))) (2^234))
    (y : Pf Γ (.eq (ρ (p.role 2)) (τ (p.role 2))) (2^234))
    (a : Pf Γ (.eq (ρ (p.role 3)) (τ (p.role 3))) (2^234))
    (z : Pf Γ (.eq (ρ (p.role 5)) (τ (p.role 5))) (2^234))
    (o : Pf Γ (.eq (ρ (p.role 6)) (τ (p.role 6))) (2^234)) : M.Agree := by
  have out : p.role 4 = p.out := by cases p <;> rfl
  have h : Pf Γ (.eq (ρ (p.role 0)) (τ (p.role 0))) (2^234) := by
    rw [table,M.shared]
    exact pad (Order.AtRank.refl (by decide) M.base.eq _) (by decide)
  have b : Pf Γ (.eq (ρ (p.role 4)) (τ (p.role 4))) (2^234) := by
    rw [out]; exact pad M.value (by decide)
  exact Fin.cases h (Fin.cases x (Fin.cases y (Fin.cases a (Fin.cases b
    (Fin.cases z (Fin.cases o fun i => i.elim0))))))

theorem split (M : Match p Γ ρ τ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z)
    (eq : Pf Γ (.eq (ρ z) (τ z)) d) (hr : r < p.count := by decide) :
    Pf Γ (.eq (ρ x) (τ x)) (d+2^225) ∧ Pf Γ (.eq (ρ y) (τ y)) (d+2^225) :=
  projectPair M.base eq (M.left.node r x y z h hr) (M.right.node r x y z h hr)

theorem lit (M : Match p Γ ρ τ) (r : Nat) (x : Fin (1+p.width)) (j : Nat)
    (h : nth r p.body = numeralF x j) (hr : r < p.count := by decide) (hj : j ≤ 31 := by decide) :
    Pf Γ (.eq (ρ x) (τ x)) 70000 :=
  sameLit M.base hj (M.left.lit r x j h hr) (M.right.lit r x j h hr)

theorem build (M : Match p Γ ρ τ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z)
    (a : Pf Γ (.eq (ρ x) (τ x)) d) (b : Pf Γ (.eq (ρ y) (τ y)) e)
    (hr : r < p.count := by decide) :
    Pf Γ (.eq (ρ z) (τ z)) (2 * max d e + 400000) :=
  buildPair M.base (pad a (le_max_left ..)) (pad b (le_max_right ..))
    (M.left.node r x y z h hr) (M.right.node r x y z h hr)

private theorem tailAgree {ρ τ : Fin (1+Policy.tail.width) → Fin n} (M : Match .tail Γ ρ τ) :
    M.Agree := by
  have u := (M.split 3 9 6 5 rfl M.code).2
  have t := tailSame M.base (M.left.lit 1 8 1 rfl) M.left.sum
     (M.right.lit 1 8 1 rfl) M.right.sum u
  have addr := M.build 4 9 7 4 rfl (M.lit 0 9 0 rfl) t
  have child := (M.split 5 3 2 1 rfl M.stack).2
  exact M.finish (pad addr (by decide)) (pad M.value (by decide))
    (pad child (by decide)) (pad M.value (by decide)) (pad M.value (by decide))

private theorem orderAgree {ρ τ : Fin (1+Policy.lt.width) → Fin n} (M : Match .lt Γ ρ τ) :
    M.Agree := by
  have s := (M.split 17 14 2 1 rfl M.code).2
  have t := (M.split 16 18 3 2 rfl s).2
  have u := (M.split 15 15 4 3 rfl t).2
  have v := (M.split 14 18 5 4 rfl u).2
  have args := M.split 13 6 21 5 rfl v
  have p := (M.split 12 16 7 6 rfl args.1).2
  have q := (M.split 11 16 8 7 rfl p).2
  have x := (M.split 10 22 9 8 rfl q).1
  have st := M.build 18 18 20 0 rfl (M.lit 0 18 0 rfl) M.stack
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad st (by decide))
    (pad M.value (by decide)) (pad (M.lit 1 17 1 rfl) (by decide))

private theorem someAgree {ρ τ : Fin (1+Policy.some.width) → Fin n} (M : Match .some Γ ρ τ) :
    M.Agree := by
  have p := (M.split 23 18 1 0 rfl M.code).2
  have q := (M.split 22 23 2 1 rfl p).2
  have t := (M.split 21 19 3 2 rfl q).2
  have args := M.split 20 4 26 3 rfl t
  have u := (M.split 19 18 5 4 rfl args.1).2
  have v := (M.split 18 23 6 5 rfl u).2
  have r := (M.split 17 20 7 6 rfl v).2
  have s := (M.split 16 23 8 7 rfl r).2
  have x := (M.split 15 9 27 8 rfl s).2
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
    (pad (M.lit 0 23 0 rfl) (by decide)) (pad (M.lit 1 22 1 rfl) (by decide))

private theorem allAgree {ρ τ : Fin (1+Policy.all.width) → Fin n} (M : Match .all Γ ρ τ) :
    M.Agree := by
  have p := (M.split 24 19 1 0 rfl M.code).2
  have q := (M.split 23 24 2 1 rfl p).2
  have t := (M.split 22 20 3 2 rfl q).2
  have args := M.split 21 4 27 3 rfl t
  have u := (M.split 20 18 5 4 rfl args.1).2
  have v := (M.split 19 24 6 5 rfl u).2
  have r := (M.split 18 21 7 6 rfl v).2
  have s := (M.split 17 24 8 7 rfl r).2
  have x := (M.split 16 9 28 8 rfl s).2
  exact M.finish (pad x (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
    (pad (M.lit 0 24 0 rfl) (by decide)) (pad (M.lit 1 23 1 rfl) (by decide))

theorem agree (M : Match p Γ ρ τ) : M.Agree := by
  cases p with
  | head =>
    have t := (M.split 2 5 4 0 rfl M.stack).1
    exact M.finish (pad t (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | zero =>
    exact M.finish (pad M.value (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad (M.lit 0 4 0 rfl) (by decide)) (pad M.value (by decide))
  | constant v =>
    exact M.finish (pad M.value (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 4 1 rfl (by simp [count])) (by decide))
  | neg =>
    have x := (M.split 2 5 4 3 rfl M.code).2
    exact M.finish (pad x (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 0 0 1 rfl) (by decide))
  | gate g =>
    have t := (M.split 3 7 4 3 rfl M.code (by simp [count])).2
    have args := M.split 2 6 5 4 rfl t (by simp [count])
    exact M.finish (pad args.1 (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 0 0 1 rfl (by simp [count])) (by decide))
  | next =>
    have t := (M.split 5 6 3 2 rfl M.code).2
    have u := (M.split 4 7 4 3 rfl t).2
    have x := (M.split 3 5 8 4 rfl u).1
    exact M.finish (pad x (by decide)) (pad M.value (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 7 1 rfl) (by decide))
  | add =>
    have t := (M.split 5 4 1 0 rfl M.code).2
    have u := (M.split 4 4 2 1 rfl t).2
    have args := M.split 3 9 3 2 rfl u
    have y := (M.split 2 8 5 3 rfl args.2).1
    exact M.finish (pad args.1 (by decide)) (pad y (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | mul =>
    have t := (M.split 6 5 1 0 rfl M.code).2
    have u := (M.split 5 4 2 1 rfl t).2
    have args := M.split 4 10 3 2 rfl u
    have y := (M.split 3 9 6 3 rfl args.2).1
    exact M.finish (pad args.1 (by decide)) (pad y (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad M.value (by decide))
  | eq =>
    have t := (M.split 5 3 1 0 rfl M.code).2
    have u := (M.split 4 5 2 1 rfl t).2
    have args := M.split 3 9 8 2 rfl u
    exact M.finish (pad args.1 (by decide)) (pad args.2 (by decide)) (pad M.stack (by decide))
      (pad M.value (by decide)) (pad (M.lit 1 4 1 rfl) (by decide))
  | tail => exact M.tailAgree
  | lt => exact M.orderAgree
  | some => exact M.someAgree
  | all => exact M.allAgree

end Match

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
