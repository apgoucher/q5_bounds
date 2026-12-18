import Q5Bounds.Q5.Lower.RootTranslate
import Q5Bounds.Q5.Lower.SubstClosure

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0.SetArithmetic (Symbols)
open CodePair (join)
open RejectPath
open Code
variable {S : Symbols} {L M d z x a b : Nat} {T A : Rows}
def graphRow (T : Rows) (d z : Nat) := T (join d z)
def matchRow (A : Rows) (x a : Nat) := A 0 x a

def TableClosed (L M : Nat) (S : Symbols) (T A : Rows) : Prop :=
  ∀ d, d < L → ∀ x, x < L → ∀ y, y < L → ∀ a, a < L → ∀ b, b < L →
    (∀ z, z < L → z < 2 →
     Inst.force M (fun d => graphRow T d z) d (bvar x) (Code.eq z (x+d)) ∧
     Inst.force M (fun d => graphRow T d z) d (zero Nat) (base S z) ∧
     (graphRow T (d+1) 0 x a → Inst.force M (fun d => graphRow T d z) d (succ x) (unary S z a)) ∧
     (graphRow T (d+2) 1 x a → graphRow T (d+2) 0 y b →
       Inst.force M (fun d => graphRow T d z) d (binary 2 x y) (double a b (sum S z)) ∧
       Inst.force M (fun d => graphRow T d z) d (binary 3 x y) (double a b (prod S z)))) ∧
    Inst.force M A 0 (join 0 0) bot ∧ Inst.force M A 0 (join 1 0) (arr bot bot) ∧
    (graphRow T 1 0 x a → graphRow T 1 0 y b → Inst.force M A 0 (equal x y) (ex (conj a b))) ∧
    (matchRow A x a → Inst.force M A 0 (join 4 x) (Code.neg a)) ∧
    (matchRow A x a → matchRow A y b →
      Inst.force M A 0 (op 5 x y) (bi 5 a b) ∧ Inst.force M A 0 (op 6 x y) (bi 6 a b) ∧
      Inst.force M A 0 (op 7 x y) (bi 7 a b) ∧ Inst.force M A 0 (op 8 x y) (bi 8 a b)) ∧
    (matchRow A x a → Inst.force M A 0 (quant 9 x) (Code.all (arr (dom S) a)) ∧
      Inst.force M A 0 (quant 10 x) (Code.ex (conj (dom S) a)))

private theorem pair (a b : Nat) : a+b ≤ join a b := Nat.add_le_pair ..
private theorem op_le (k x y : Nat) : x+y ≤ op k x y :=
  (pair ..).trans (Nat.right_le_pair k _)
private theorem arr_le (x y : Nat) : x+y ≤ arr x y := op_le 7 x y
private theorem neg_le (x : Nat) : x ≤ Code.neg x := (Nat.le_add_right ..).trans (arr_le ..)
private theorem conj_le (x y : Nat) : x+y ≤ Code.conj x y := by
  have := neg_le y
  have := arr_le x (Code.neg y)
  have := neg_le (arr x (Code.neg y))
  unfold Code.conj; omega
private theorem ex_le (x : Nat) : x ≤ Code.ex x :=
  (neg_le x).trans ((Nat.right_le_pair 9 _).trans (neg_le (Code.all _)))
private theorem double_le (a b c : Nat) : a+b ≤ double a b c :=
  (Nat.add_le_add_left ((Nat.le_add_right ..).trans (conj_le b c)) a).trans
    ((conj_le ..).trans ((ex_le ..).trans (ex_le ..)))
private theorem binary_le (k x y : Nat) : x+y+2 ≤ binary k x y := by
  have := pair 2 (join k (join x (join y 0)))
  have := pair k (join x (join y 0))
  have := pair x (join y 0)
  have := pair y 0
  change _ ≤ join 2 (join k (join x (join y 0)))
  omega

theorem TableClosed.term (c : TableClosed L M S T A) (lt : M < L) (room : 2 ≤ M)
    (h : Graph S d z x a) (hz : z < 2) (size : d+x+a < M) : graphRow T d z x a := by
  have r : 0 < L := by omega
  induction h with
  | @var d z i =>
    have : i ≤ bvar i := Nat.right_le_pair 0 i
    exact ((c d (by omega) i (by omega) 0 r 0 r 0 r).1 z (by omega) hz).1 size
  | @nil d z => exact ((c d (by omega) 0 r 0 r 0 r 0 r).1 z (by omega) hz).2.1 size
  | @step d z x a _ ih =>
    have sx : x+1 ≤ succ x := by
      change _ ≤ join 2 (join 1 (join x 0))
      have := pair x 0
      have := pair 1 (join x 0)
      have := pair 2 (join 1 (join x 0))
      omega
    have sa : a ≤ unary S z a :=
      (Nat.le_add_right ..).trans ((conj_le ..).trans (ex_le ..))
    exact ((c d (by omega) x (by omega) 0 r a (by omega) 0 r).1 z (by omega) hz).2.2.1
      (ih (by decide) (by omega)) size
  | @add d z x y a b _ _ ih jh =>
    have := binary_le 2 x y
    have := double_le a b (sum S z)
    exact (((c d (by omega) x (by omega) y (by omega) a (by omega) b (by omega)).1 z (by omega) hz).2.2.2
      (ih (by decide) (by omega)) (jh (by decide) (by omega))).1 size
  | @mul d z x y a b _ _ ih jh =>
    have := binary_le 3 x y
    have := double_le a b (prod S z)
    exact (((c d (by omega) x (by omega) y (by omega) a (by omega) b (by omega)).1 z (by omega) hz).2.2.2
      (ih (by decide) (by omega)) (jh (by decide) (by omega))).2 size

theorem TableClosed.form (c : TableClosed L M S T A) (lt : M < L) (room : 2 ≤ M)
    (h : Match S x a) (size : 0+x+a < M) : matchRow A x a := by
  have r : 0 < L := by omega
  induction h with
  | low => exact (c 0 r 0 r 0 r 0 r 0 r).2.1 size
  | high => exact (c 0 r 0 r 0 r 0 r 0 r).2.2.1 size
  | @eq x y a b l g =>
    have : 1+x+y ≤ equal x y := by
      change _ ≤ join 3 (join 0 (join x y))
      have := pair 3 (join 0 (join x y))
      have := pair 0 (join x y)
      have := pair x y
      omega
    have := (conj_le a b).trans (ex_le _)
    exact (c 0 r x (by omega) y (by omega) a (by omega) b (by omega)).2.2.2.1
      (c.term lt room l (by decide) (by omega)) (c.term lt room g (by decide) (by omega)) size
  | @neg x a _ ih =>
    have := pair 4 x
    have := neg_le a
    exact (c 0 r x (by omega) 0 r a (by omega) 0 r).2.2.2.2.1 (ih (by omega)) size
  | @bin k x y a b lo hi _ _ ih jh =>
    have := op_le k x y
    have : a+b ≤ bi k a b := by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl|rfl|rfl|rfl
      · exact conj_le a b
      · exact (Nat.add_le_add_right (neg_le a) b).trans (arr_le ..)
      · exact arr_le a b
      · exact (arr_le a b).trans ((Nat.le_add_right ..).trans (conj_le ..))
    have ok := (c 0 r x (by omega) y (by omega) a (by omega) b (by omega)).2.2.2.2.2.1
      (ih (by omega)) (jh (by omega))
    rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl|rfl|rfl|rfl
    · exact ok.1 size
    · exact ok.2.1 size
    · exact ok.2.2.1 size
    · exact ok.2.2.2 size
  | @all x a _ ih =>
    have : x ≤ quant 9 x := (Nat.right_le_pair 0 x).trans (Nat.right_le_pair 9 _)
    have : a ≤ Code.all (arr (dom S) a) :=
      (Nat.le_add_left ..).trans ((arr_le ..).trans (Nat.right_le_pair 9 _))
    exact ((c 0 r x (by omega) 0 r a (by omega) 0 r).2.2.2.2.2.2 (ih (by omega))).1 size
  | @ex x a _ ih =>
    have : x ≤ quant 10 x := (Nat.right_le_pair 0 x).trans (Nat.right_le_pair 10 _)
    have : a ≤ Code.ex (Code.conj (dom S) a) :=
      (Nat.le_add_left ..).trans ((conj_le ..).trans (ex_le ..))
    exact ((c 0 r x (by omega) 0 r a (by omega) 0 r).2.2.2.2.2.2 (ih (by omega))).2 size

open Inst (seen)

def Missing (S : Symbols) (L x a : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 1 < M ∧
    0+x+a < M ∧ TableClosed L M S (seen L l c m 0) (seen L l c m 1) ∧ ¬ seen L l c m 1 0 x a

theorem accepted (h : Match S x a) : ¬ Missing S L x a := by
  rintro ⟨_,hl,_,_,_,_,_,_,r,s,hc,miss⟩
  exact miss (hc.form hl r h s)

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
