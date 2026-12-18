import Q5Bounds.Q5.Lower.MatrixEvalLimit
import Q5Bounds.Q5.Lower.MatrixEvalRows

/-! # Bounded arithmetic for a finite table test

The upper bound on table variables is a parameter of the formula.
Intermediate values, including nested pair codes, can exceed that
parameter. Each auxiliary existential is instead bounded by a term
computed from the expression and its current arguments. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.Limited
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open RawEndpoint (Bounded)

variable {B : SortContext sig}

abbrev Form (B : SortContext sig) := Formula sig B []
def top : Arg (N::B) := .bvar .here
def prev : Arg (N::N::B) := .bvar (.there .here)
def succ (x : Arg B) : Arg B := .app (σ := sig) .succ (.cons x .nil)
def plus (x y : Arg B) : Arg B := .app (σ := sig) .add (.cons x (.cons y .nil))
def times (x y : Arg B) : Arg B := .app (σ := sig) .mul (.cons x (.cons y .nil))
def numeral : Nat → Arg B
  | 0 => .app (σ := sig) .zero .nil
  | n+1 => succ (numeral n)

def wks (ρ : Nat → Arg B) : Nat → Arg (N::B) := fun i => shift (ρ i)
def assign (ρ : Nat → Arg B) (i j : Nat) : Arg (N::B) :=
  if j = i then top else shift (ρ j)
def values (η : Assignment B) (ρ : Nat → Arg B) (i : Nat) : Nat := readArg (ρ i) η

theorem values_wks (η : Assignment B) (ρ : Nat → Arg B) (x : Nat) :
    values (bind η x) (wks ρ) = values η ρ := funext fun _ => shift_value ..

theorem values_assign (η : Assignment B) (ρ : Nat → Arg B) (i x : Nat) :
    values (bind η x) (assign ρ i) = extend (values η ρ) i x := by
  funext j
  unfold values assign extend
  split
  · rfl
  · exact shift_value (ρ j) η x

theorem numeral_eval (η : Assignment B) (n : Nat) : readArg (numeral n) η = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-- A strict bound for all three operations on inputs below x and y. -/
def cap (x y : Arg B) : Arg B :=
  succ (plus (plus (times x x) (times y y)) (plus (times x y) (plus x y)))

theorem cap_bound (op : Op) (x y : Arg B) (η : Assignment B) {a b : Nat}
    (u : a < readArg x η) (v : b < readArg y η) :
    op.eval a b < readArg (cap x y) η := by
  let X := readArg x η
  let Y := readArg y η
  have xx : a*a ≤ X*X := Nat.mul_le_mul u.le u.le
  have yy : b*b ≤ Y*Y := Nat.mul_le_mul v.le v.le
  have xy : a*b ≤ X*Y := Nat.mul_le_mul u.le v.le
  change op.eval a b < X*X + Y*Y + (X*Y + (X+Y)) + 1
  change a < X at u
  change b < Y at v
  cases op
  · change a + b < _; omega
  · change a * b < _; omega
  · rw [Op.eval,Nat.pair]; split <;> omega

def bound (ρ : Nat → Arg B) : E → Arg B
  | .var i => succ (ρ i)
  | .lit n => succ (numeral n)
  | .bin _ x y => cap (bound ρ x) (bound ρ y)

theorem bound_spec (x : E) (ρ : Nat → Arg B) (η : Assignment B) :
    x.eval (values η ρ) < readArg (bound ρ x) η := by
  induction x with
  | var => exact Nat.lt_succ_self _
  | lit n =>
    change n < readArg (numeral n) η + 1
    rw [numeral_eval]
    exact Nat.lt_succ_self _
  | bin op _ _ ih jh => exact cap_bound op _ _ η ih jh

def exLt (t : Arg B) (p : Form (N::B)) : Form B :=
  .existsE N ((RawEndpoint.lt (.bvar .here) (shift t)).conj p)

def allLt (t : Arg B) (p : Form (N::B)) : Form B :=
  .forallE N ((RawEndpoint.lt (.bvar .here) (shift t)).imp p)

theorem exLt_spec (t : Arg B) (p : Form (N::B)) (η : Assignment B) :
    (exLt t p).satisfies η ↔ ∃ x, x < readArg t η ∧ p.satisfies (bind η x) :=
  exists_congr fun x => and_congr (limit_iff t η x) Iff.rfl

theorem allLt_spec (t : Arg B) (p : Form (N::B)) (η : Assignment B) :
    (allLt t p).satisfies η ↔ ∀ x, x < readArg t η → p.satisfies (bind η x) :=
  forall_congr' fun x => imp_congr (limit_iff t η x) Iff.rfl

def operation (x y z : Arg B) : Op → Form B
  | .add => .equal (plus x y) z
  | .mul => .equal (times x y) z
  | .pair => .conj
      (.imp (RawEndpoint.lt x y) (.equal (plus (times y y) x) z))
      (.imp (.neg (RawEndpoint.lt x y)) (.equal (plus (plus (times x x) x) y) z))

theorem operation_bounded (op : Op) (x y z : Arg B) : Bounded (operation x y z op) := by
  cases op
  · exact .eq ..
  · exact .eq ..
  · exact .and (.imp (.less ..) (.eq ..)) (.imp (.neg (.less ..)) (.eq ..))

theorem operation_spec (op : Op) (x y z : Arg B) (η : Assignment B) :
    (operation x y z op).satisfies η ↔ op.eval (readArg x η) (readArg y η) = readArg z η := by
  cases op
  · rfl
  · rfl
  · change (((RawEndpoint.lt x y).satisfies η →
        readArg y η * readArg y η + readArg x η = readArg z η) ∧
      (¬(RawEndpoint.lt x y).satisfies η →
        readArg x η * readArg x η + readArg x η + readArg y η = readArg z η)) ↔
        Nat.pair (readArg x η) (readArg y η) = readArg z η
    rw [less_iff,Nat.pair]
    split <;> simp [*]

def graph {B : SortContext sig} (ρ : Nat → Arg B) (z : Arg B) : E → Form B
  | .var i => .equal (ρ i) z
  | .lit n => .equal (numeral n) z
  | .bin op x y => exLt (bound ρ x) (.conj (graph (wks ρ) top x)
      (exLt (bound (wks ρ) y) (.conj (graph (wks (wks ρ)) top y)
        (operation prev top (shift (shift z)) op))))

theorem graph_bounded (x : E) (ρ : Nat → Arg B) (z : Arg B) : Bounded (graph ρ z x) := by
  induction x generalizing B with
  | var | lit => exact .eq ..
  | bin op x y ih jh =>
    exact .exLt _ (.and (ih ..) (.exLt _ (.and (jh ..) (operation_bounded op ..))))

private theorem two_args (ρ : Nat → Arg B) (x y : E) (η : Assignment B) (p : Nat → Nat → Prop) :
    (∃ a, a < readArg (bound ρ x) η ∧ x.eval (values η ρ) = a ∧
      ∃ b, b < readArg (bound (wks ρ) y) (bind η a) ∧ y.eval (values η ρ) = b ∧ p a b) ↔
    p (x.eval (values η ρ)) (y.eval (values η ρ)) := by
  constructor
  · rintro ⟨a,_,rfl,b,_,rfl,h⟩
    exact h
  · intro h
    refine ⟨_,bound_spec x ρ η,rfl,_,?_,rfl,h⟩
    have k := bound_spec y (wks ρ) (bind η (x.eval (values η ρ)))
    rwa [values_wks] at k

theorem graph_spec (x : E) (ρ : Nat → Arg B) (z : Arg B) (η : Assignment B) :
    (graph ρ z x).satisfies η ↔ x.eval (values η ρ) = readArg z η := by
  induction x generalizing B with
  | var => rfl
  | lit n => change readArg (numeral n) η = readArg z η ↔ _; rw [numeral_eval]; rfl
  | bin op x y ih jh =>
    rw [graph,exLt_spec]
    apply Iff.trans _ (two_args ρ x y η (fun a b => op.eval a b = readArg z η))
    apply exists_congr
    intro a
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ih,values_wks]; rfl
    · rw [exLt_spec]
      apply exists_congr
      intro b
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · rw [jh,values_wks,values_wks]; rfl
      · rw [operation_spec,shift_value,shift_value]; rfl

def compareAt (ρ : Nat → Arg B) (x y : E) (lt : Bool) : Form B :=
  exLt (bound ρ x) (.conj (graph (wks ρ) top x)
    (exLt (bound (wks ρ) y) (.conj (graph (wks (wks ρ)) top y)
      (if lt then RawEndpoint.lt prev top else .equal prev top))))

theorem compare_bounded (ρ : Nat → Arg B) (x y : E) (lt : Bool) :
    Bounded (compareAt ρ x y lt) := by
  unfold compareAt
  refine .exLt _ (.and (graph_bounded ..) (.exLt _ (.and (graph_bounded ..) ?_)))
  split
  · exact .less ..
  · exact .eq ..

theorem compare_spec (ρ : Nat → Arg B) (x y : E) (lt : Bool) (η : Assignment B) :
    (compareAt ρ x y lt).satisfies η ↔
      if lt then x.eval (values η ρ) < y.eval (values η ρ)
      else x.eval (values η ρ) = y.eval (values η ρ) := by
  rw [compareAt,exLt_spec]
  apply Iff.trans _ (two_args ρ x y η (fun a b => if lt then a < b else a = b))
  apply exists_congr
  intro a
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [graph_spec,values_wks]; rfl
  · rw [exLt_spec]
    apply exists_congr
    intro b
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [graph_spec,values_wks,values_wks]; rfl
    · split
      · exact less_iff ..
      · rfl

def compile {B : SortContext sig} (L : Arg B) (ρ : Nat → Arg B) : P → Form B
  | .eq x y => compareAt ρ x y false
  | .lt x y => compareAt ρ x y true
  | .neg p => .neg (compile L ρ p)
  | .either p q => .disj (compile L ρ p) (compile L ρ q)
  | .both p q => .conj (compile L ρ p) (compile L ρ q)
  | .imp p q => .imp (compile L ρ p) (compile L ρ q)
  | .iff p q => .iff (compile L ρ p) (compile L ρ q)
  | .all i p => allLt L (compile (shift L) (assign ρ i) p)
  | .ex i p => exLt L (compile (shift L) (assign ρ i) p)

theorem bounded (p : P) (L : Arg B) (ρ : Nat → Arg B) : Bounded (compile L ρ p) := by
  induction p generalizing B with
  | eq | lt => exact compare_bounded ..
  | neg _ ih => exact .neg (ih ..)
  | both _ _ ih jh => exact .and (ih ..) (jh ..)
  | either _ _ ih jh => exact .or (ih ..) (jh ..)
  | imp _ _ ih jh => exact .imp (ih ..) (jh ..)
  | iff _ _ ih jh => exact .iff (ih ..) (jh ..)
  | all _ _ ih => exact .allLt _ (ih ..)
  | ex _ _ ih => exact .exLt _ (ih ..)

/-- The free term L is shifted under each quantifier, so variable
updates inside the test never change its original value. -/
theorem spec (p : P) (L : Arg B) (ρ : Nat → Arg B) (η : Assignment B) :
    (compile L ρ p).satisfies η ↔ p.limited (readArg L η) (values η ρ) := by
  induction p generalizing B with
  | eq x y => exact compare_spec ρ x y false η
  | lt x y => exact compare_spec ρ x y true η
  | neg _ ih => exact not_congr (ih L ρ η)
  | either _ _ ih jh => exact or_congr (ih L ρ η) (jh L ρ η)
  | both _ _ ih jh => exact and_congr (ih L ρ η) (jh L ρ η)
  | imp _ _ ih jh => exact imp_congr (ih L ρ η) (jh L ρ η)
  | iff _ _ ih jh => exact iff_congr (ih L ρ η) (jh L ρ η)
  | all i q ih =>
    rw [compile,allLt_spec,P.limited]
    apply forall_congr'
    intro x
    apply imp_congr Iff.rfl
    rw [ih,shift_value,values_assign]
  | ex i q ih =>
    rw [compile,exLt_spec,P.limited]
    apply exists_congr
    intro x
    apply and_congr Iff.rfl
    rw [ih,shift_value,values_assign]

end Q5Bounds.Q5.Lower.MatrixEval.Limited
