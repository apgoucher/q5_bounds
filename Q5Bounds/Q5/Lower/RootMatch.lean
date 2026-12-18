import Q5Bounds.Q5.Lower.Frontend.TestRank
import Q5Bounds.Q5.Lower.TheoryCheck
import Q5Bounds.Q5.Lower.RootClose

/-! # An arithmetic certificate of disagreement at the translated root

Registers 9 and 10 contain the two body codes. Registers 2–4 and 14
are local to the certificate. We emit each of the five defining formulas
as arithmetic expressions built out of pairing. In particular a change
of the graph target in register 20 changes every occurrence of that
parameter, including occurrences below binders.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric

open LaverWA0
open SetArithmetic (Symbols)
open CodePair (join)
open RejectPath.Inst (seen)
open Coding (pair num)

namespace Emit

private def low : E := pair (E.lit 0) (.lit 0)
private def arr (a b : E) := op 7 a b
private def neg (a : E) := arr a low
private def conj (a b : E) := neg (arr a (neg b))
private def all (a : E) := pair (E.lit 9) a
private def ex (a : E) := neg (all (neg a))
private def eq (i j : E) := op 3 (bvar i) (bvar j)
private def mem (i j : E) := pair (E.lit 2) (pair (bvar i) (pair (bvar j) (.lit 0)))
private def bi : Nat → E → E → E
  | 5,a,b => conj a b
  | 6,a,b => arr (neg a) b
  | 7,a,b => arr a b
  | _,a,b => conj (arr a b) (arr b a)
private def double (a b c : E) := ex (ex (conj a (conj b c)))

private theorem read_arr (ρ : Nat → Nat) (a b : E) :
    (arr a b).eval ρ = Code.arr (a.eval ρ) (b.eval ρ) := rfl
private theorem read_neg (ρ : Nat → Nat) (a : E) :
    (neg a).eval ρ = Code.neg (a.eval ρ) := rfl
private theorem read_conj (ρ : Nat → Nat) (a b : E) :
    (conj a b).eval ρ = Code.conj (a.eval ρ) (b.eval ρ) := rfl
private theorem read_all (ρ : Nat → Nat) (a : E) :
    (all a).eval ρ = Code.all (a.eval ρ) := rfl
private theorem read_ex (ρ : Nat → Nat) (a : E) :
    (ex a).eval ρ = Code.ex (a.eval ρ) := rfl
private theorem read_eq (ρ : Nat → Nat) (i j : E) :
    (eq i j).eval ρ = Code.eq (i.eval ρ) (j.eval ρ) := rfl
private theorem read_double (ρ : Nat → Nat) (a b c : E) :
    (double a b c).eval ρ = Code.double (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  rw [double,read_ex,read_ex,read_conj,read_conj]
  rfl
private theorem read_low (ρ : Nat → Nat) : low.eval ρ = Code.bot := rfl
private theorem read_bi (ρ : Nat → Nat) (i : Nat) (a b : E) :
    (bi i a b).eval ρ = Code.bi i (a.eval ρ) (b.eval ρ) := by
  unfold bi Code.bi
  split <;> simp only [read_arr,read_neg,read_conj]

private def shift {n} (σ : Fin n → E) : Fin (n+1) → E :=
  Fin.cases (.lit 0) (fun i => Table.plus (σ i) (.lit 1))

private def pure {n} (σ : Fin n → E) : HF.Formula n → E
  | .bot => low
  | .eq i j => eq (σ i) (σ j)
  | .mem i j => mem (σ i) (σ j)
  | .imp a b => arr (pure σ a) (pure σ b)
  | .all p => all (pure (shift σ) p)

private theorem read_pure {n} (ρ : Nat → Nat) (σ : Fin n → E) (p : HF.Formula n) :
    (pure σ p).eval ρ = Code.pure (fun i => (σ i).eval ρ) p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ih jh => rw [pure,read_arr,ih,jh,Code.pure]
  | all a ih =>
    rw [pure,read_all,ih,Code.pure]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private def dom (S : Symbols) := pure (fun _ => .lit 0) S.domain
private def base (S : Symbols) (z : E) := pure (fun _ => z) S.zero
private def unary (S : Symbols) (z a : E) :=
  ex (conj a (pure (SetArithmetic.two (.lit 0) (Table.plus z (.lit 1))) S.succ))
private def sum (S : Symbols) (z : E) :=
  pure (SetArithmetic.three (.lit 1) (.lit 0) (Table.plus z (.lit 2))) S.add
private def prod (S : Symbols) (z : E) :=
  pure (SetArithmetic.three (.lit 1) (.lit 0) (Table.plus z (.lit 2))) S.mul

private theorem read_dom (ρ : Nat → Nat) (S : Symbols) : (dom S).eval ρ = Code.dom S :=
  read_pure ρ _ _
private theorem read_base (ρ : Nat → Nat) (S : Symbols) (z : E) :
    (base S z).eval ρ = Code.base S (z.eval ρ) := read_pure ρ _ _

private theorem read_two (ρ : Nat → Nat) (a b : E) :
    (fun i => (SetArithmetic.two a b i).eval ρ) = SetArithmetic.two (a.eval ρ) (b.eval ρ) :=
  SetArithmetic.two_map (E.eval ρ) _ _

private theorem read_three (ρ : Nat → Nat) (a b c : E) :
    (fun i => (SetArithmetic.three a b c i).eval ρ) =
    SetArithmetic.three (a.eval ρ) (b.eval ρ) (c.eval ρ) :=
  SetArithmetic.three_map (E.eval ρ) _ _ _

private theorem read_unary (ρ : Nat → Nat) (S : Symbols) (z a : E) :
    (unary S z a).eval ρ = Code.unary S (z.eval ρ) (a.eval ρ) := by
  rw [unary,read_ex,read_conj,read_pure,read_two]
  rfl
private theorem read_sum (ρ : Nat → Nat) (S : Symbols) (z : E) :
    (sum S z).eval ρ = Code.sum S (z.eval ρ) := by
  rw [sum,read_pure,read_three]
  rfl
private theorem read_prod (ρ : Nat → Nat) (S : Symbols) (z : E) :
    (prod S z).eval ρ = Code.prod S (z.eval ρ) := by
  rw [prod,read_pure,read_three]
  rfl

def check (S : Symbols) : P :=
  let d := E.var 15
  let x := E.var 16
  let y := E.var 17
  let a := E.var 18
  let b := E.var 19
  let z := E.var 20
  let k := E.lit 0
  let i := E.lit 1
  let j := E.lit 2
  let T := fun w t => Table.row 0 (pair w t)
  let A := Table.row 1 k
  let fit := fun w u v => P.lt (Table.plus (Table.plus w u) v) (.var 14)
  let tg := fun u v => P.imp (fit d u v) (T d z u v)
  let tf := fun u v => P.imp (fit k u v) (A u v)
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <|
  .both (.all 20 <| .imp (.lt z j) <|
    .both (tg (bvar x) (eq z (Table.plus x d))) <|
    .both (tg (zero E) (base S z)) <|
    .both (.imp (T (Table.plus d i) k x a) (tg (succ x) (unary S z a))) <|
    .imp (T (Table.plus d j) i x a) <| .imp (T (Table.plus d j) k y b) <|
    .both (tg (binary 2 x y) (double a b (sum S z)))
      (tg (binary 3 x y) (double a b (prod S z)))) <|
  .both (tf (pair k k) low) <|
  .both (tf (pair i k) (arr low low)) <|
  .both (.imp (T i k x a) (.imp (T i k y b) (tf (equal x y) (ex (conj a b))))) <|
  .both (.imp (A x a) (tf (pair (E.lit 4) x) (neg a))) <|
  .both (.imp (A x a) <| .imp (A y b) <|
    .both (tf (op 5 x y) (bi 5 a b)) <|
    .both (tf (op 6 x y) (bi 6 a b)) <|
    .both (tf (op 7 x y) (bi 7 a b)) (tf (op 8 x y) (bi 8 a b))) <|
  .imp (A x a) <|
  .both (tf (quant 9 x) (all (arr (dom S) a))) (tf (quant 10 x) (ex (conj (dom S) a)))

open private Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row from Q5Bounds.Q5.Lower.MatrixEvalFinite
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.aval
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.atSeen
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.natPair
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.natNum from Q5Bounds.Q5.Lower.TheoryCheck
open RejectPath.TheoryCode (aval atSeen natPair natNum)

set_option maxHeartbeats 520000 in
theorem check_iff {L : Nat} (S : Symbols) (ρ : Nat → Nat) :
    (check S).limited L ρ ↔ TableClosed L (ρ 14) S
      (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [TableClosed,RejectPath.Inst.force,graphRow,matchRow,
    check,bvar,op,zero,succ,app,binary,equal,quant,P.limited,
    Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,Table.pair_eval,Table.num_eval,aval,
    read_arr,read_neg,read_conj,read_all,read_ex,read_eq,read_double,read_low,read_bi,
    read_dom,read_base,read_sum,read_prod,read_unary,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

end Emit

/-- Search for a finite set of comparison triples closed under every rule
and omitting the proposed pair. The search bound covers the candidate
table and the comparison rules at the same time. -/
def mismatch (S : Symbols) : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (.lit 1) (.var 14)) <|
  .both (.lt (Table.plus (Table.plus (.lit 0) (.var 9)) (.var 10)) (.var 14)) <|
  .both (Emit.check S) (.neg (Table.row 1 (.lit 0) (.var 9) (.var 10)))

theorem mismatch_iff {L : Nat} (S : Symbols) (ρ : Nat → Nat) :
    (mismatch S).limited L ρ ↔ Missing S L (ρ 9) (ρ 10) := by
  let ctx := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 1 < M ∧
    0+ρ 9+ρ 10 < M ∧ (Emit.check S).limited L (ctx M l c m) ∧
      ¬ seen L l c m 1 0 (ρ 9) (ρ 10)) ↔ _
  simp only [Emit.check_iff]
  rfl

theorem mismatch_depth (S : Symbols) :
    Q5Bounds.Frontend.Uniform.testDepth (mismatch S) = 34 := rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
