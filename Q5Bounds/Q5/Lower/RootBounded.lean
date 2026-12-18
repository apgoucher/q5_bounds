import Q5Bounds.Q5.Lower.Frontend.TestRank
import Q5Bounds.Q5.Lower.RootNumeric
import Q5Bounds.Q5.Lower.TheoryCheck

/-! # Finite, unbounded-depth rejection certificate for malformed bounded matrices -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open CodePair (join)
open RejectPath

open Inst (seen force)

variable {L M n d x y : Nat} {T A : Rows}

def Closed (L M : Nat) (T A : Rows) : Prop :=
  ∀ n, n < L → ∀ d, d < L → ∀ x, x < L → ∀ y, y < L →
    (x < n → force M T n d (bvar (x+d))) ∧
    force M T n d (zero Nat) ∧
    (T n d x → force M T n d (succ x)) ∧
    (T n d x → T n d y → force M T n d (binary 2 x y) ∧ force M T n d (binary 3 x y)) ∧
    force M A n 0 (join 0 0) ∧ force M A n 0 (join 1 0) ∧
    (T n 0 x → T n 0 y → force M A n 0 (equal x y)) ∧
    (T n 1 x → T n 1 y → force M A n 0 (ltCode x y)) ∧
    (A n 0 x → force M A n 0 (join 4 x)) ∧
    (4 < d → d < 9 → A n 0 x → A n 0 y → force M A n 0 (op d x y)) ∧
    (T n 2 x → A (n+1) 0 y → force M A n 0 (exCode x y) ∧ force M A n 0 (allCode x y))

private theorem pair (a b : Nat) : a+b ≤ join a b := Nat.add_le_pair ..
private theorem bin (k x y : Nat) : x+y+2 ≤ binary k x y := by
  have := pair 2 (join k (join x (join y 0)))
  have := pair k (join x (join y 0))
  have := pair x (join y 0)
  have := pair y 0
  change _ ≤ join 2 (join k (join x (join y 0)))
  omega
private theorem atom (x y : Nat) : x+y ≤ equal x y :=
  (pair ..).trans ((Nat.right_le_pair ..).trans (Nat.right_le_pair ..))
private theorem quantBd (k x : Nat) : k+x ≤ quant k x :=
  (Nat.add_le_add_left (Nat.right_le_pair 0 x) k).trans (pair ..)
private theorem lessBd (x y : Nat) : x+y+2 ≤ ltCode x y := by
  let e := succ (bvar 0)
  change _ ≤ quant 10 (equal (binary 2 x e) y)
  have := quantBd 10 (equal (binary 2 x e) y)
  have := atom (binary 2 x e) y
  have := bin 2 x e
  omega
private theorem opBd (k x y : Nat) : k+x+y ≤ op k x y := by
  change _ ≤ join k (join x y)
  have := pair k (join x y)
  have := pair x y
  omega
private theorem guards (k j x y : Nat) :
    x+y+2 ≤ quant k (op j (ltCode (bvar 1) x) y) := by
  have := quantBd k (op j (ltCode (bvar 1) x) y)
  have := opBd j (ltCode (bvar 1) x) y
  have := lessBd (bvar 1) x
  omega

theorem Closed.terms (c : Closed L M T A) (hl : M < L) (h : Num n d x)
    (size : n+d+x < M) : T n d x := by
  have hn : n < L := by omega
  have hd : d < L := by omega
  have z : 0 < L := by omega
  induction h with
  | @var i lt => exact (c n hn d hd i (by omega) 0 z).1 lt size
  | nil => exact (c n hn d hd 0 z 0 z).2.1 size
  | @next x _ ih =>
    have : x ≤ succ x := by
      change x ≤ join 2 (join 1 (join x 0))
      exact (Nat.left_le_pair x 0).trans
        ((Nat.right_le_pair 1 _).trans (Nat.right_le_pair 2 _))
    exact (c n hn d hd x (by omega) 0 z).2.2.1 (ih (by omega)) size
  | @bin k x y hk _ _ ih jh =>
    have := bin k x y
    have r := (c n hn d hd x (by omega) y (by omega)).2.2.2.1 (ih (by omega)) (jh (by omega))
    rcases hk with rfl|rfl
    · exact r.1 size
    · exact r.2 size

theorem Closed.forms (c : Closed L M T A) (hl : M < L) (h : Valid n x)
    (size : n+0+x < M) : A n 0 x := by
  have z : 0 < L := by omega
  induction h with
  | @bot n => exact (c n (by omega) 0 z 0 z 0 z).2.2.2.2.1 size
  | @top n => exact (c n (by omega) 0 z 0 z 0 z).2.2.2.2.2.1 size
  | @eq n x y a b =>
    have := atom x y
    exact (c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.1
      (c.terms hl a (by omega)) (c.terms hl b (by omega)) size
  | @less n x y a b =>
    have := lessBd x y
    exact (c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.1
      (c.terms hl a (by omega)) (c.terms hl b (by omega)) size
  | @neg n x _ ih =>
    have := pair 4 x
    exact (c n (by omega) 0 z x (by omega) 0 z).2.2.2.2.2.2.2.2.1 (ih (by omega)) size
  | @bin n k x y lo hi _ _ ih jh =>
    have := opBd k x y
    exact (c n (by omega) k (by omega) x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.1
      lo (Nat.lt_succ_of_le hi) (ih (by omega)) (jh (by omega)) size
  | @ex n x y a _ ih =>
    have : x+y+2 ≤ exCode x y := guards 10 5 x y
    exact ((c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.2
      (c.terms hl a (by omega)) (ih (by omega))).1 size
  | @all n x y a _ ih =>
    have : x+y+2 ≤ allCode x y := guards 9 7 x y
    exact ((c n (by omega) 0 z x (by omega) y (by omega)).2.2.2.2.2.2.2.2.2.2
      (c.terms hl a (by omega)) (ih (by omega))).2 size

def rules : P :=
  let n := E.var 15
  let d := E.var 16
  let x := E.var 17
  let y := E.var 18
  let z := E.lit 0
  let j := fun (a b : E) => Coding.pair a b
  let T := fun e => Table.row 0 n e
  let A := Table.row 1 n z
  let hit := fun k d a => P.imp (.lt (Table.plus (Table.plus n d) a) (.var 14)) (Table.row k n d a)
  let f := hit 1 z
  let u := hit 0 d
  .all 15 <| .all 16 <| .all 17 <| .all 18 <|
  .both (.imp (.lt x n) (u (bvar (Table.plus x d)))) <|
  .both (u (zero E)) <|
  .both (.imp (T d x) (u (succ x))) <|
  .both (.imp (T d x) (.imp (T d y) (.both (u (binary 2 x y)) (u (binary 3 x y))))) <|
  .both (f (j z z)) <| .both (f (j (.lit 1) z)) <|
  .both (.imp (T z x) (.imp (T z y) (f (equal x y)))) <|
  .both (.imp (T (.lit 1) x) (.imp (T (.lit 1) y) (f (ltCode x y)))) <|
  .both (.imp (A x) (f (j (.lit 4) x))) <|
  .both (.imp (.lt (.lit 4) d) (.imp (.lt d (.lit 9)) (.imp (A x) (.imp (A y) (f (j d (j x y))))))) <|
  .imp (T (.lit 2) x) (.imp (Table.row 1 (Table.plus n (.lit 1)) z y)
    (.both (f (exCode x y)) (f (allCode x y))))

open private Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row from Q5Bounds.Q5.Lower.MatrixEvalFinite
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.aval
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.atSeen
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.natPair
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.natNum from Q5Bounds.Q5.Lower.TheoryCheck
open TheoryCode (aval atSeen natPair natNum)
set_option maxHeartbeats 480000 in
theorem rules_iff (ρ : Nat → Nat) : rules.limited L ρ ↔
    Closed L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [Closed,force,rules,bvar,op,zero,succ,app,binary,
    equal,ltCode,exCode,allCode,quant,P.limited,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,
    Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

def Miss (L x : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    1+0+x < M ∧ Closed L M (seen L l c m 0) (seen L l c m 1) ∧ ¬ seen L l c m 1 1 0 x

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (.lit 1) (.var 9)) (.var 14)) <|
  .both rules (.neg (Table.row 1 (.lit 1) (.lit 0) (.var 9)))

theorem missing_iff (ρ : Nat → Nat) : missing.limited L ρ ↔ Miss L (ρ 9) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    1+0+ρ 9 < M ∧ rules.limited L (S M l c m) ∧ ¬ seen L l c m 1 1 0 (ρ 9)) ↔ _
  simp only [rules_iff]
  rfl

theorem no_miss (ok : Valid 1 x) : ¬ Miss L x := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,h,miss⟩
  exact miss (h.forms hl ok size)

def bad : P := .ex 9 (.ex 10 (.both (.eq (.var 1) (Coding.pair (E.var 9) (.var 10))) missing))

theorem bad_iff {z t : Nat} :
    bad.limited L (data z (join x t)) ↔ x < L ∧ t < L ∧ Miss L x := by
  change (∃ i, i < L ∧ ∃ j, j < L ∧ join x t = join i j ∧
    missing.limited L (extend (extend (data z (join x t)) 9 i) 10 j)) ↔ _
  simp only [missing_iff,CodePair.join_eq]
  constructor
  · rintro ⟨_,lt,_,ht,⟨rfl,rfl⟩,r⟩; exact ⟨lt,ht,r⟩
  · rintro ⟨lt,ht,r⟩; exact ⟨_,lt,_,ht,⟨rfl,rfl⟩,r⟩

theorem safe {T : YesMetaZFC.Logic.FirstOrder.Theory LaverWA0.WholenessProof.lang} :
    Rejector T bad := by
  intro p hp D z L hit
  exact no_miss (valid hp) (bad_iff.mp hit).2.2

theorem depth : Q5Bounds.Frontend.Uniform.testDepth bad = 28 := rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
