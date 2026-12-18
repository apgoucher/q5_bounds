import Q5Bounds.Q5.Lower.MatrixEvalLimit
import Q5Bounds.Q5.Lower.MatrixEvalTable
import Q5Bounds.Q5.Lower.SubstSyntax

/-! # A finite table certificate for failed substitutions

A certificate lists a set of triples closed under every substitution
rule with conclusion weight below M. The weight d + x + y counts
binder depth and both codes. A quantifier decreases the code enough
to pay for the increase in depth. Thus absence from a closed table
refutes the given instance even for a very small search bound.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst

open CodePair (join)
variable {M L f t d x y : Nat} {T A : Rows}

def force (M : Nat) (R : Rows) (d x y : Nat) := d+x+y < M → R d x y

/-- Two clauses are specific to the variable map. The rest of the
closure conditions are independent of which substitution is tested. -/
def Rules (L M : Nat) (U V T A : Rows) : Prop :=
  ∀ d, d < L → ∀ a, a < L → ∀ b, b < L → ∀ x, x < L → ∀ y, y < L → ∀ k, k < L →
    (a < d → force M T d (join 0 a) (join 0 a)) ∧ U d a y ∧ V d a y ∧
    (T d a x → force M T d (join 2 (join a 0)) (join 2 (join x 0))) ∧
    force M A d (join 0 0) (join 0 0) ∧
    force M A d (join 1 0) (join 1 0) ∧
    (T d a x → T d b y → force M A d (join 2 (join a (join b 0))) (join 2 (join x (join y 0)))) ∧
    (T d a x → T d b y → force M A d (join 3 (join a b)) (join 3 (join x y))) ∧
    (A d a x → force M A d (join 4 a) (join 4 x)) ∧
    (4 < k → k < 9 → A d a x → A d b y → force M A d (join k (join a b)) (join k (join x y))) ∧
    (8 < k → k < 11 → A (d+1) a x → force M A d (join k a) (join k x))

private theorem pair (a b : Nat) : a + b ≤ join a b := Nat.add_le_pair ..

theorem Rules.complete {U V : Rows} {I : Action} (h : Rules L M U V T A) (hl : M < L)
    (terms : ∀ {d a x}, (∃ c, Cert.MappedTerms I f t d a x c) → d+a+x < M → T d a x)
    (s : ∃ c, Cert.MappedForms I f t d x y c) (size : d+x+y < M) : A d x y := by
  obtain ⟨_,s⟩ := s
  have z : 0 < L := by omega
  induction s with
  | @bot d => exact (h d (by omega) 0 z 0 z 0 z 0 z 0 z).2.2.2.2.1 size
  | @top d => exact (h d (by omega) 0 z 0 z 0 z 0 z 0 z).2.2.2.2.2.1 size
  | @rel d a b x y _ _ l r =>
    have := pair b 0
    have := pair y 0
    have := pair a (join b 0)
    have := pair x (join y 0)
    have := pair 2 (join a (join b 0))
    have := pair 2 (join x (join y 0))
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) 0 z).2.2.2.2.2.2.1
      (terms ⟨_,l⟩ (by omega)) (terms ⟨_,r⟩ (by omega)) size
  | @eq d a b x y _ _ l r =>
    have := pair a b
    have := pair x y
    have := pair 3 (join a b)
    have := pair 3 (join x y)
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) 0 z).2.2.2.2.2.2.2.1
      (terms ⟨_,l⟩ (by omega)) (terms ⟨_,r⟩ (by omega)) size
  | @neg d a x _ _ ih =>
    have := pair 4 a
    have := pair 4 x
    exact (h d (by omega) a (by omega) 0 z x (by omega) 0 z 0 z).2.2.2.2.2.2.2.2.1
      (ih (by omega)) size
  | @bin d a b x y k _ _ lo hi _ _ ih jh =>
    have := pair a b
    have := pair x y
    have := pair k (join a b)
    have := pair k (join x y)
    exact (h d (by omega) a (by omega) b (by omega) x (by omega) y (by omega) k (by omega)).2.2.2.2.2.2.2.2.2.1
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) (jh (by omega)) size
  | @quant d a x k _ lo hi _ ih =>
    have := pair k a
    have := pair k x
    exact (h d (by omega) a (by omega) 0 z x (by omega) 0 z k (by omega)).2.2.2.2.2.2.2.2.2.2
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) size

def Closed (L M f t : Nat) (T A : Rows) : Prop :=
  Rules L M (fun d _ _ => t ≠ 0 → force M T d (join 0 d) t)
    (fun d a _ => a < f → force M T d (join 1 a) (join 1 a)) T A

theorem Closed.terms (h : Closed L M f t T A) (hl : M < L) (s : Terms f t d x y)
    (size : d+x+y < M) : T d x y := by
  have z : 0 < L := by omega
  have hd : d < L := by omega
  obtain ⟨_,s⟩ := s
  induction s with
  | @bound i lt => exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).1 lt size
  | insert nz => exact (h d hd 0 z 0 z 0 z 0 z 0 z).2.1 nz size
  | @free i _ lt m =>
    unfold keep at m
    subst_vars
    have := pair 1 i
    exact (h d hd i (by omega) 0 z 0 z 0 z 0 z).2.2.1 lt size
  | @app a b _ _ ih =>
    have := pair a 0
    have := pair b 0
    have := pair 2 (join a 0)
    have := pair 2 (join b 0)
    exact (h d hd a (by omega) 0 z b (by omega) 0 z 0 z).2.2.2.1 (ih (by omega)) size

theorem Closed.forms (h : Closed L M f t T A) (hl : M < L) (s : Forms f t d x y)
    (size : d+x+y < M) : A d x y :=
  Rules.complete (I := keep) (f := f) (t := t) h hl (fun m => h.terms hl m) s size

def seen (L l c m k : Nat) : Rows := fun d x y =>
  let i := address k d x y
  i < l ∧ ∃ q, q < L ∧ c = q * (m*(i+1)+1) + 1

/-- This is one finite test with six number variables. The two table
columns refer to term and formula instances respectively. -/
def closeCheck : P :=
  let d := E.var 15
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let k := E.var 20
  let f := E.var 9
  let t := E.var 12
  let atD := fun i u v => Table.row i d u v
  let T := atD 0
  let A := atD 1
  let hit := fun (R : E → E → P) u v =>
    P.imp (.lt (Table.plus (Table.plus d u) v) (.var 14)) (R u v)
  let j := fun (u v : E) => Coding.pair u v
  let bnd := j (.lit 0)
  let fr := j (.lit 1)
  let app := fun u => j (.lit 2) (j u (.lit 0))
  let rel := fun u v => j (.lit 2) (j u (j v (.lit 0)))
  let eq := fun u v => j (.lit 3) (j u v)
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <| .all 20 <|
  .both (.imp (.lt a d) (hit T (bnd a) (bnd a))) <|
  .both (.imp (.neg (.eq t (.lit 0))) (hit T (bnd d) t)) <|
  .both (.imp (.lt a f) (hit T (fr a) (fr a))) <|
  .both (.imp (T a x) (hit T (app a) (app x))) <|
  .both (hit A (bnd (.lit 0)) (bnd (.lit 0))) <|
  .both (hit A (fr (.lit 0)) (fr (.lit 0))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (rel a b) (rel x y)))) <|
  .both (.imp (T a x) (.imp (T b y) (hit A (eq a b) (eq x y)))) <|
  .both (.imp (A a x) (hit A (j (.lit 4) a) (j (.lit 4) x))) <|
  .both (.imp (.lt (.lit 4) k) (.imp (.lt k (.lit 9))
    (.imp (A a x) (.imp (A b y) (hit A (j k (j a b)) (j k (j x y))))))) <|
  .imp (.lt (.lit 8) k) (.imp (.lt k (.lit 11))
    (.imp (Table.row 1 (Table.plus d (.lit 1)) a x) (hit A (j k a) (j k x))))

set_option maxHeartbeats 1000000 in
private theorem close_iff (ρ : Nat → Nat) :
    closeCheck.limited L ρ ↔ Closed L (ρ 14) (ρ 9) (ρ 12)
      (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [closeCheck,P.limited,Table.row,Table.plus,Table.times,
    Table.one,Table.pair_eval,E.eval,Op.eval,extend,if_true,if_false]
  rfl

/-- 9 = context length, 12 = substitution, 13 and 21 = input and output.
The finite table uses private registers, without changing an outer path. -/
def missing (k : Nat) : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (Table.plus (.lit 0) (.var 13)) (.var 21)) (.var 14)) <|
  .both closeCheck (.neg (Table.row k (.lit 0) (.var 13) (.var 21)))

def Absent (L f t k x y : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+x+y < M ∧
    Closed L M f t (seen L l c m 0) (seen L l c m 1) ∧ ¬ seen L l c m k 0 x y

theorem missing_iff (ρ : Nat → Nat) (k : Nat) :
    (missing k).limited L ρ ↔ Absent L (ρ 9) (ρ 12) k (ρ 13) (ρ 21) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+ρ 13+ρ 21 < M ∧
    closeCheck.limited L (S M l c m) ∧ ¬ seen L l c m k 0 (ρ 13) (ρ 21)) ↔ _
  simp only [close_iff]
  rfl

theorem absent_term (s : Terms f t 0 x y) : ¬ Absent L f t 0 x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,closed,miss⟩
  exact miss (closed.terms hl s size)

theorem absent_form (s : Forms f t 0 x y) : ¬ Absent L f t 1 x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,closed,miss⟩
  exact miss (closed.forms hl s size)

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst
