import Q5Bounds.Q5.Lower.SubstUnaryRows

/-! # Arithmetic compilation of the unary comparison table -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
open CodePair (join)
open Inst (seen)
variable {L : Nat}

/-- Table lookup uses tag 2, free term scope tag 3 and the
substitution list tag 4. -/
def extraCheck : P :=
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let f := E.var 9
  let small := fun p => P.lt p (.var 14)
  let z := E.lit 0
  let i := Table.plus x (.lit 1)
  let cons := op 1 a b
  let fr := Coding.pair (E.lit 1) a
  let app := op 2 a z
  let J := Table.row 2
  let S := fun p => Table.row 3 z p z
  let V := fun n s => Table.row 4 n s z
  .all 16 <| .all 17 <| .all 18 <| .all 19 <|
  .both (.imp (small cons) (J cons z a)) <|
  .both (.imp (J b x y) (.imp (small cons) (.imp (small i) (.imp (small y) (J cons i y))))) <|
  .both (.imp (.lt a f) (.imp (small fr) (S fr))) <|
  .both (.imp (S a) (.imp (small app) (S app))) <|
  .both (.imp (small z) (V z z)) <|
  .imp (S a) (.imp (V x b) (.imp (small i) (.imp (small cons) (V i cons))))

private theorem extra_iff (ρ : Nat → Nat) :
    extraCheck.limited L ρ ↔ Extra L (ρ 14) (ρ 9)
      (seen L (ρ 2) (ρ 3) (ρ 4) 2) (seen L (ρ 2) (ρ 3) (ρ 4) 3)
      (seen L (ρ 2) (ρ 3) (ρ 4) 4) := Iff.rfl

def closeCheck : P :=
  let d := E.var 15
  let a := E.var 16
  let b := E.var 17
  let x := E.var 18
  let y := E.var 19
  let k := E.var 20
  let f := E.var 10
  let tag := E.var 7
  let is := fun i => P.eq tag (.lit i)
  let succ := fun a => Table.plus a (.lit 1)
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
  .both (.both (.imp (is 29) (.imp (.lt (.lit 0) f) (hit T (fr (.lit 0)) (bnd d))))
               (.imp (is 29) (.imp (.lt (succ a) f) (hit T (fr (succ a)) (fr a))))) <|
  .both (.both (.imp (is 30) (.imp (.lt a f) (hit T (fr a) (fr (succ a)))))
               (.imp (is 31) (.imp (.lt a f) (.imp (Table.row 2 t a y) (hit T (fr a) y))))) <|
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
    closeCheck.limited L ρ ↔ Closed L (ρ 14) (ρ 10) (ρ 7) (ρ 12)
      (seen L (ρ 2) (ρ 3) (ρ 4) 2)
      (seen L (ρ 2) (ρ 3) (ρ 4) 0) (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [closeCheck,P.limited,Table.row,Table.plus,Table.times,
    Table.one,Table.pair_eval,E.eval,Op.eval,extend,if_true,if_false]
  rfl

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
  .both (.lt (Table.plus (Table.plus (.lit 0) (.var 13)) (.var 21)) (.var 14)) <|
  .both (.lt (.var 12) (.var 14)) <|
  .both (.lt (.var 10) (.var 14)) <|
  .both extraCheck <| .both closeCheck <|
  .either (.neg (Table.row 1 (.lit 0) (.var 13) (.var 21)))
    (.both (.eq (.var 7) (.lit 31)) (.neg (Table.row 4 (.var 10) (.var 12) (.lit 0))))

theorem missing_iff (ρ : Nat → Nat) :
    missing.limited L ρ ↔ Miss L (ρ 9) (ρ 10) (ρ 7) (ρ 12) (ρ 13) (ρ 21) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ 0+ρ 13+ρ 21 < M ∧
    ρ 12 < M ∧ ρ 10 < M ∧ extraCheck.limited L (S M l c m) ∧ closeCheck.limited L (S M l c m) ∧
      (¬ seen L l c m 1 0 (ρ 13) (ρ 21) ∨ (ρ 7 = 31 ∧ ¬ seen L l c m 4 (ρ 10) (ρ 12) 0))) ↔ _
  simp only [close_iff,extra_iff]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
