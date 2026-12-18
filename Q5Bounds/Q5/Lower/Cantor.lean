import Q5Bounds.Q5.Lower.FiniteTypes

/-! # The fast-growing hierarchy through ε₀

Write `add a b` for appending ω^b on the right of a Cantor sum.
We prove the recurrence on syntax, so no well-ordering assumption
is needed. On Cantor normal forms these are the usual fundamental
sequences with n+1 summands at a successor exponent.
-/
namespace Q5Bounds.Q5.Lower.Hierarchy

inductive Term where
  | zero
  | add (prefixTerm exponent : Term)

open Term

def copies (a b : Term) : Nat → Term
  | 0 => a
  | k+1 => add (copies a b k) b

/-- Predecessor at successors. At a limit descend into the last
exponent or replace its final successor by n+1 copies. -/
def atIndex (n : Nat) : Term → Term
  | zero => zero
  | add a zero => a
  | add a (add b zero) => copies a b (n+1)
  | add a (add b (add c d)) => add a (atIndex n (add b (add c d)))

/-- Denote a Cantor sum by an operator. A power of ω is interpreted
one type higher, with the diagonal step as its initial argument. -/
def lift : Term → (i : Nat) → Obj (i+2)
  | zero, _ => fun f => f
  | add a b, i => fun f => lift b (i+1) (step i) (lift a i f)

def fast (a : Term) : Nat → Nat := lift a 0 Nat.succ

theorem fast_zero (n : Nat) : fast zero n = n+1 := rfl

theorem fast_succ (a : Term) (n : Nat) :
    fast (add a zero) n = (fast a)^[n+1] n := rfl

private theorem repeated (a b : Term) (i n : Nat) (f : Obj (i+1)) :
    lift (copies a b n) i f =
      (lift b (i+1) (step i) : Obj (i+1) → Obj (i+1))^[n] (lift a i f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let op : Obj (i+1) → Obj (i+1) := lift b (i+1) (step i)
    exact (congrArg op ih).trans (Function.iterate_succ_apply' op n (lift a i f)).symm

theorem lift_limit (a b c : Term) (i : Nat) (f : Obj (i+1)) :
    lift (add a (add b c)) i f =
      diag i (fun n => lift (atIndex n (add a (add b c))) i f) := by
  induction c generalizing i a b with
  | zero =>
    simp only [atIndex, repeated]
    rfl
  | add c d _ ih =>
    rw [lift, ih b c (i+1) (step i)]
    rfl

theorem fast_limit (a b c : Term) (n : Nat) :
    fast (add a (add b c)) n = fast (atIndex n (add a (add b c))) n := by
  unfold fast
  erw [lift_limit a b c 0 Nat.succ]
  rfl

/-- t₀ = 1, t₁ = ω, t₂ = ω^ω and tₖ₊₁ = ω^(tₖ). -/
def omegaTower (k : Nat) : Term := (add zero)^[k] (add zero zero)

/-- Index from zero with ε₀[0] = 1. All lower limits use atIndex,
including ω[n] = n+1. Successor stages use n+1 iterations. -/
def fastEpsilon (n : Nat) := fast (omegaTower n) n

private theorem compose_lift (i : Nat) (a : Term) :
    cascade i (lift a i) = fast ((add zero)^[i] a) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => exact ih (add zero a)

theorem level_eq (n : Nat) : level n n = fastEpsilon n :=
  congrFun (compose_lift n (add zero zero)) n

end Q5Bounds.Q5.Lower.Hierarchy
