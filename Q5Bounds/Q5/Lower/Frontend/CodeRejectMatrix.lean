import Q5Bounds.Q5.Lower.Frontend.CodeRejectRename

/-! # The translated rejection matrix ignores the answer slot

Use the same variable for the input and the answer, then track the
unused slot through every bound, comparison, and arithmetic graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

open Q5Bounds.Theory
open CodeInduction.ForcedFinish.Link
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {B : SortContext sig} {i : Variable B N} {z : Arg B} {ρ : Nat → Arg B}

private def Ready (i : Variable B N) (ρ : Nat → Arg B) := ∀ j, Safe i (ρ j)

private theorem Ready.push (a : Ready i ρ) : Ready (.there i) (wks ρ) :=
  fun j => (a j).shifted

private theorem Ready.assignAt (a : Ready i ρ) (k : Nat) :
    Ready (.there i) (MatrixEval.Limited.assign ρ k) := by
  intro j
  unfold MatrixEval.Limited.assign
  split
  · exact here
  · exact (a j).shifted

private theorem literal (j : Nat) : Safe i (numeral j) := by
  induction j with
  | zero => exact .zero
  | succ _ ih => exact ih.succ

private theorem Ready.limit (a : Ready i ρ) (x : E) : Safe i (bound ρ x) := by
  induction x with
  | var j => exact (a j).succ
  | lit n => exact (literal n).succ
  | bin o x y h g =>
    exact (((h.prod h).sum (g.prod g)).sum ((h.prod g).sum (h.sum g))).succ

private theorem Ready.term (a : Ready i ρ) (c : Safe i z) (x : E) :
    Stable i (MatrixEval.Limited.graph ρ z x) := by
  induction x generalizing B with
  | var j => exact eq (a j) c
  | lit n => exact eq (literal n) c
  | bin o x y ih jh =>
    rw [MatrixEval.Limited.graph]
    have u := exBound (a.push.limit y) ((jh a.push.push here).and
      (op o here.shifted here c.shifted.shifted))
    exact exBound (a.limit x) ((ih a.push here).and u)

private theorem Ready.cmp (a : Ready i ρ) (x y : E) (less : Bool) :
    Stable i (MatrixEval.Limited.compareAt ρ x y less) := by
  unfold MatrixEval.Limited.compareAt
  have endpt : Stable (B:=N::N::B) (.there (.there i))
      (if less then RawEndpoint.lt prev top else .equal prev top) := by
    split
    · exact lt here.shifted here
    · exact eq here.shifted here
  have u := exBound (a.push.limit y) ((a.push.push.term here y).and endpt)
  exact exBound (a.limit x) ((a.push.term here x).and u)

private theorem Ready.form (a : Ready i ρ) (c : Safe i z) (p : P) :
    Stable i (MatrixEval.Limited.compile z ρ p) := by
  induction p generalizing B with
  | eq x y => exact a.cmp x y false
  | lt x y => exact a.cmp x y true
  | neg p ih => exact (ih a c).neg
  | either p q ih jh => exact (ih a c).or (jh a c)
  | both p q ih jh => exact (ih a c).and (jh a c)
  | imp p q ih jh => exact (ih a c).arrow (jh a c)
  | iff p q ih jh => exact (ih a c).both (jh a c)
  | all j p ih => exact allBound c (ih (a.assignAt j) c.shifted)
  | ex j p ih => exact exBound c (ih (a.assignAt j) c.shifted)

private def answer : Variable [N,N,N] N := .there .here

private theorem init : Ready answer repeated := by
  intro j
  rcases j with _|(_|j)
  · exact .var (by intro h; cases h)
  · exact .var (by intro h; cases h)
  · exact .zero

def diagonal := SetArithmetic.three (0 : Fin 3) 2 2

theorem matrix_eq : rename diagonal Accept.matrix = Accept.matrix := by
  unfold Accept.matrix
  rw [repeated_eq]
  apply init.form (z:=top) (.var (by intro h; cases h)) MatrixEval.reject
    ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind.bind.bind diagonal
  intro j h
  cases j with
  | here => rfl
  | there j =>
    cases j with
    | here => exact (h rfl).elim
    | there j =>
      cases j with
      | here => rfl
      | there j => cases j

end Q5Bounds.Frontend.SetProof.Rejection
end
