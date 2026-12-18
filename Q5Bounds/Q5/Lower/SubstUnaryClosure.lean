import Q5Bounds.Q5.Lower.MatrixEvalRows
import Q5Bounds.Q5.Lower.SubstUnarySyntax
import Q5Bounds.Q5.Lower.SubstClosure

/-! # Finite closure for the three unary transformations

Rows for list lookup, term scope and list typing share the search
limit with the comparison of formulas. A sublist can be much larger
than an individual field. Its bound is kept separate.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open CodePair (join)
open Inst (force)
variable {M L f k₀ v d x y : Nat} {J T A S V : Rows}

def Closed (L M f k₀ v : Nat) (J T A : Rows) : Prop :=
  Inst.Rules L M
    (fun d a _ => (k₀ = 29 → 0 < f → force M T d (join 1 0) (join 0 d)) ∧
      (k₀ = 29 → a+1 < f → force M T d (join 1 (a+1)) (join 1 a)))
    (fun d a y => (k₀ = 30 → a < f → force M T d (join 1 a) (join 1 (a+1))) ∧
      (k₀ = 31 → a < f → J v a y → force M T d (join 1 a) y)) T A

private theorem pair (a b : Nat) : a + b ≤ join a b := Nat.add_le_pair ..

theorem Closed.terms (h : Closed L M f k₀ v J T A) (hl : M < L)
    (look : ∀ i y, i < M → y < M → Entry v i y → J v i y) (s : Terms f k₀ v d x y)
    (size : d+x+y < M) : T d x y := by
  have z : 0 < L := by omega
  have hd : d < L := by omega
  obtain ⟨_,s⟩ := s
  induction s with
  | insert nz => exact (nz rfl).elim
  | @bound i lt => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).1 lt size
  | @free i y lt m =>
    have := pair 1 i
    cases m with
    | top => exact (h d hd 0 z 0 z 0 z 0 z 0 z).2.1.1 rfl lt size
    | @drop _ _ a => exact (h d hd a (by omega) 0 z 0 z 0 z 0 z).2.1.2 rfl lt size
    | push => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).2.2.1.1 rfl lt size
    | get e =>
      exact (h d hd i (by omega) 0 z 0 z y (by omega) 0 z).2.2.1.2 rfl lt
        (look i y (by omega) (by omega) e) size
  | @app a b _ _ ih =>
    have := pair a 0
    have := pair b 0
    have := pair 2 (join a 0)
    have := pair 2 (join b 0)
    exact (h d hd a (by omega) 0 z b (by omega) 0 z 0 z).2.2.2.1 (ih (by omega)) size

theorem Closed.forms (h : Closed L M f k₀ v J T A) (hl : M < L)
    (look : ∀ i y, i < M → y < M → Entry v i y → J v i y) (s : Forms f k₀ v d x y)
    (size : d+x+y < M) : A d x y :=
  Inst.Rules.complete (I := Image k₀ v) (f := f) (t := 0) h hl
    (fun m => h.terms hl look m) s size

def Extra (L M f : Nat) (J S V : Rows) : Prop :=
  ∀ a, a < L → ∀ b, b < L → ∀ x, x < L → ∀ y, y < L →
    (join 1 (join a b) < M → J (join 1 (join a b)) 0 a) ∧
    (J b x y → join 1 (join a b) < M → x+1 < M → y < M → J (join 1 (join a b)) (x+1) y) ∧
    (a < f → join 1 a < M → S 0 (join 1 a) 0) ∧
    (S 0 a 0 → join 2 (join a 0) < M → S 0 (join 2 (join a 0)) 0) ∧
    (0 < M → V 0 0 0) ∧
    (S 0 a 0 → V x b 0 → x+1 < M → join 1 (join a b) < M → V (x+1) (join 1 (join a b)) 0)

theorem Extra.look (h : Extra L M f J S V) (hl : M < L) (hv : v < M)
    (i y : Nat) (hi : i < M) (hy : y < M) (e : Entry v i y) : J v i y := by
  have z : 0 < L := by omega
  induction e with
  | @head a b =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) 0 z 0 z).1 hv
  | @tail a b x y _ ih =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) x (by omega) y (by omega)).2.1
      (ih (by omega) (by omega) hy) hv hi hy

theorem Extra.scope (h : Extra L M f J S V) (hl : M < L) (a : Scoped f x) (hx : x < M) :
    S 0 x 0 := by
  have z : 0 < L := by omega
  induction a with
  | @free i lt =>
    have := pair 1 i
    exact (h i (by omega) 0 z 0 z 0 z).2.2.1 lt hx
  | @app i _ ih =>
    have := pair 2 (join i 0)
    have := pair i 0
    exact (h i (by omega) 0 z 0 z 0 z).2.2.2.1 (ih (by omega)) hx

theorem Extra.array (h : Extra L M f J S V) (hl : M < L) (r : ArrayOf f x y)
    (hx : x < M) (hy : y < M) : V x y 0 := by
  have z : 0 < L := by omega
  induction r with
  | empty => exact (h 0 z 0 z 0 z 0 z).2.2.2.2.1 hx
  | @cons n b a first _ ih =>
    have := pair 1 (join a b)
    have := pair a b
    exact (h a (by omega) b (by omega) n (by omega) 0 z).2.2.2.2.2
      (h.scope hl first (by omega)) (ih (by omega) (by omega)) hx hy

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
