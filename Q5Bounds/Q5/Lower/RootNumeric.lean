import Q5Bounds.Q5.Lower.MatrixEvalRows

/-! # Recognizing the numerical matrix grammar

The guard for less-than introduces a variable. A guard inside a
bounded quantifier introduces two. A variable in a term must refer to
one of the original slots after accounting for these shifts.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open RawEndpoint (Bounded)
open CodePair (join)
open MatrixCode (term form)

inductive Num (n d : Nat) : Nat → Prop
  | var {i} (h : i < n) : Num n d (bvar (i+d))
  | nil : Num n d (zero Nat)
  | next {x} (s : Num n d x) : Num n d (succ x)
  | bin {k x y} (hk : k = 2 ∨ k = 3) (a : Num n d x) (b : Num n d y) : Num n d (binary k x y)

inductive Valid : Nat → Nat → Prop
  | bot {n} : Valid n (join 0 0)
  | top {n} : Valid n (join 1 0)
  | eq {n x y} (l : Num n 0 x) (r : Num n 0 y) : Valid n (equal x y)
  | less {n x y} (l : Num n 1 x) (r : Num n 1 y) : Valid n (ltCode x y)
  | neg {n x} (s : Valid n x) : Valid n (join 4 x)
  | bin {n k x y} (lo : 5 ≤ k) (hi : k ≤ 8) (l : Valid n x) (r : Valid n y) :
      Valid n (op k x y)
  | ex {n x y} (l : Num n 2 x) (r : Valid (n+1) y) : Valid n (exCode x y)
  | all {n x y} (l : Num n 2 x) (r : Valid (n+1) y) : Valid n (allCode x y)

variable {B : SortContext sig} {x d n : Nat}

private def shifted (d : Nat) (t : Arg B) := match d with
  | 0 => term t
  | 1 => term (shift t)
  | _ => term (shift (shift t))

private theorem lt {s : sig.SortSymbol} (i : Variable B s) : i.index < B.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

set_option maxHeartbeats 900000 in
private theorem each (t : Arg B) (hd : d ≤ 2) : Num B.length d (shifted d t) := by
  match t with
  | .bvar i =>
    have lt := lt i
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .var lt
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil =>
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) =>
    have h := each a hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .next h
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) =>
    have h := each a hd
    have g := each b hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .bin (.inl rfl) h g
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) =>
    have h := each a hd
    have g := each b hd
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> exact .bin (.inr rfl) h g
termination_by t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem valid {p : Formula sig B []} (b : Bounded p) : Valid B.length (form p) := by
  induction b with
  | top => exact .top
  | bot => exact .bot
  | eq m n => exact .eq (each m (d := 0) (by decide)) (each n (d := 0) (by decide))
  | less m n => rw [form_lt]; exact .less (each m (d := 1) (by decide)) (each n (d := 1) (by decide))
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .bin (k := 5) (by decide) (by decide) ih jh
  | or _ _ ih jh => exact .bin (k := 6) (by decide) (by decide) ih jh
  | imp _ _ ih jh => exact .bin (k := 7) (by decide) (by decide) ih jh
  | iff _ _ ih jh => exact .bin (k := 8) (by decide) (by decide) ih jh
  | exLt t _ ih => rw [form_ex]; exact .ex (each t (d := 2) (by decide)) ih
  | allLt t _ ih => rw [form_all]; exact .all (each t (d := 2) (by decide)) ih

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
