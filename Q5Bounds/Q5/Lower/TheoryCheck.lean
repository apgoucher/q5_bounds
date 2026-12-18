import Q5Bounds.Q5.Lower.TheoryClosure
import Q5Bounds.Q5.Lower.SubstReject

/-! # Running the ZF schema check inside the arithmetic verifier

The inner table shadows the proof path in registers 2–4. It checks the
sentence in register 10. Its window ends at register 14. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open Inst (seen)
variable {L : Nat}

def slots (n k d i j : E) : P :=
  .either (.both (.lt i (Table.plus (Table.plus d k) (.lit 1))) (.eq j i))
    (.both (.neg (.lt i (Table.plus d (.lit 3)))) (.both
      (.lt i (Table.plus (Table.plus d (.lit 3)) n)) (.eq j (Table.plus i k))))

def rules (k : Nat) : P :=
  let n := E.var 15
  let d := E.var 16
  let i := E.var 17
  let j := E.var 18
  let u := E.var 19
  let v := E.var 20
  let body := fun t => Table.row 0 (pair (E.lit k) (pair n t))
  let small := fun x => P.lt (Table.plus (Table.plus n d) x) (.var 14)
  let add := fun x y => P.imp (small x) (.imp (small y) (body d x y))
  let slot := slots n (.lit k) d
  .all 15 <| .all 16 <| .all 17 <| .all 18 <| .all 19 <| .all 20 <|
  .both (add (.lit 0) (.lit 0)) <|
  .both (.imp (slot i j) (.imp (slot u v)
    (.both (add (eqAt i u) (eqAt j v)) (add (memAt i u) (memAt j v))))) <|
  .both (.imp (body d i j) (.imp (body d u v) (add (op 7 i u) (op 7 j v)))) <|
  .imp (body (Table.plus d (.lit 1)) i j) (add (allAt i) (allAt j))

def closeRules : P :=
  let n := E.var 15
  let p := E.var 16
  let q := E.var 17
  let body := fun k => Table.row 0 (pair (E.lit k) (pair n (.lit 0)))
  let axiomAt := fun m x => Table.row 1 m x (.lit 0)
  let add := fun x => P.imp (.lt (Table.plus n x) (.var 14)) (axiomAt n x)
  .all 15 <| .all 16 <| .all 17 <|
  .both (.imp (body 0 p p) (add (sepAt p))) <|
  .both (.imp (body 1 p q) (add (collAt p q)))
    (.imp (axiomAt (Table.plus n (.lit 1)) p) (add (allAt p)))

def missing : P :=
  .ex 14 <| .ex 2 <| .ex 3 <| .ex 4 <|
    .both (.lt (.var 10) (.var 14)) <|
    .both (.both (rules 0) (.both (rules 1) closeRules))
      (.neg (Table.row 1 (.lit 0) (.var 10) (.lit 0)))

private theorem slot_iff (ρ : Nat → Nat) (n k d i j : E) :
    (slots n k d i j).limited L ρ ↔
      Slot (n.eval ρ) (k.eval ρ) (d.eval ρ) (i.eval ρ) (j.eval ρ) :=
  or_congr Iff.rfl (and_congr not_lt Iff.rfl)

open private Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row
  from Q5Bounds.Q5.Lower.MatrixEvalFinite
private theorem aval (ρ : Nat → Nat) (i j : E) :
    (Table.plus i j).eval ρ = i.eval ρ + j.eval ρ := rfl
private theorem atSeen (L l c m k d x y : Nat) :
    (pair k (pair d (pair x y)) < l ∧
      ∃ q, q < L ∧ c = q * (m * (pair k (pair d (pair x y)) + 1) + 1) + 1) ↔
    seen L l c m k d x y := Iff.rfl

private theorem natPair (a b : Nat) : pair a b = join a b := rfl
private theorem natNum (i : Nat) : num i = i := rfl

set_option maxHeartbeats 280000 in
private theorem rules_iff (ρ : Nat → Nat) (k : Nat) :
    (rules k).limited L ρ ↔ Rules L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0) k := by
  simp (config := {decide := true}) only [Rules,force,rel,rules,eqAt,memAt,bvar,op,allAt,P.limited,
    slot_iff,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

set_option maxHeartbeats 280000 in
private theorem close_iff (ρ : Nat → Nat) :
    closeRules.limited L ρ ↔ Close L (ρ 14) (seen L (ρ 2) (ρ 3) (ρ 4) 0)
      (seen L (ρ 2) (ρ 3) (ρ 4) 1) := by
  simp (config := {decide := true}) only [Close,flag,rel,ax,closeRules,sepAt,collAt,someAt,memAt,bvar,op,allAt,
    P.limited,Q5Bounds.Q5.Lower.MatrixEval.Table.limited_row,Table.pair_eval,Table.num_eval,aval,E.eval,extend,if_true,if_false,atSeen]
  simp only [natPair,natNum]

theorem missing_iff (ρ : Nat → Nat) : missing.limited L ρ ↔ Missing L (ρ 10) := by
  let S := fun M l c m => Table.context (extend ρ 14 M) l c m
  change (∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧ ρ 10 < M ∧
    ((rules 0).limited L (S M l c m) ∧ (rules 1).limited L (S M l c m) ∧
      closeRules.limited L (S M l c m)) ∧ ¬ seen L l c m 1 0 (ρ 10) 0) ↔ _
  simp only [rules_iff,close_iff]
  rfl
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
