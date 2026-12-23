import Q5Bounds.Q5.Lower.SubstReject
import Q5Bounds.Q5.Lower.SubstUnaryCode

/-! # The arithmetic test on actual unary proof nodes -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open Coding (pair)
open LineCode (formula term)
open ProofCode (tree)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header Q5Bounds.Q5.Lower.MatrixEval.RejectPath.logicalTag from Q5Bounds.Q5.Lower.RejectRule

variable {T : Theory lang} {L h k u f n v x y a l : Nat}

def Select (h k u f n v x y a l : Nat) : Prop :=
  (k = 29 ∧ h = join f (join a y) ∧ u = join (join n x) l ∧ v = 0) ∨
  (k = 30 ∧ h = join f x ∧ u = join (join a y) l ∧ n = f ∧ v = 0) ∨
  (k = 31 ∧ h = join f y ∧ u = join v (join (join n x) l))

def Shape (k f n a : Nat) : Prop :=
  (k = 29 → n = f+1 ∧ a = 9) ∧ (k = 30 → a = f+1)

def selectTest : P :=
  let j := fun (a b : E) => Coding.pair a b
  let h := E.var 6
  let k := E.var 7
  let u := E.var 8
  let f := E.var 9
  let n := E.var 10
  let v := E.var 12
  let x := E.var 13
  let y := E.var 21
  let a := E.var 22
  let l := E.var 23
  let zero := P.eq v (.lit 0)
  let tag := fun i => P.eq k (.lit i)
  .either (.both (tag 29) (.both (.eq h (j f (j a y))) (.both (.eq u (j (j n x) l)) zero))) <|
  .either (.both (tag 30) (.both (.eq h (j f x)) (.both (.eq u (j (j a y) l))
    (.both (.eq n f) zero)))) <|
  .both (tag 31) (.both (.eq h (j f y)) (.eq u (j v (j (j n x) l))))

def shapeTest : P :=
  let succ := Table.plus (.var 9) (.lit 1)
  .both (.imp (.eq (.var 7) (.lit 29)) (.both (.eq (.var 10) succ) (.eq (.var 22) (.lit 9))))
    (.imp (.eq (.var 7) (.lit 30)) (.eq (.var 22) succ))

def inspect : P := .both selectTest (.either (.neg shapeTest) missing)

def bad : P :=
  .ex 9 <| .ex 10 <| .ex 12 <| .ex 13 <| .ex 21 <| .ex 22 <| .ex 23 inspect

theorem inspect_iff (ρ : Nat → Nat) :
    inspect.limited L ρ ↔ Select (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 12) (ρ 13) (ρ 21) (ρ 22) (ρ 23) ∧
    (¬ Shape (ρ 7) (ρ 9) (ρ 10) (ρ 22) ∨ Miss L (ρ 9) (ρ 10) (ρ 7) (ρ 12) (ρ 13) (ρ 21)) :=
  and_congr Iff.rfl (or_congr Iff.rfl (missing_iff ρ))

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ∃ f, f < L ∧ ∃ n, n < L ∧ ∃ v, v < L ∧ ∃ x, x < L ∧
      ∃ y, y < L ∧ ∃ a, a < L ∧ ∃ l, l < L ∧ Select (ρ 6) (ρ 7) (ρ 8) f n v x y a l ∧
      (¬ Shape (ρ 7) f n a ∨ Miss L f n (ρ 7) v x y) := by
  let env := fun f n v x y a l =>
    extend (extend (extend (extend (extend (extend (extend ρ 9 f) 10 n) 12 v) 13 x) 21 y) 22 a) 23 l
  change (∃ f, f < L ∧ ∃ n, n < L ∧ ∃ v, v < L ∧ ∃ x, x < L ∧
    ∃ y, y < L ∧ ∃ a, a < L ∧ ∃ l, l < L ∧ inspect.limited L (env f n v x y a l)) ↔ _
  simp only [inspect_iff]
  rfl

theorem good_node {F : SortContext lang} {p : OpenFormula lang F}
    (D : HilbertDerivation T F p) (e : tree D = join h (join k u))
    (read : Select h k u f n v x y a l) :
    Shape k f n a ∧ Good f n k v x y := by
  have ge : 29 ≤ k := by rcases read with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩ <;> omega
  rw [tree.eq_def,join_eq] at e
  obtain ⟨rfl,e⟩ := e
  cases D <;> simp only [join_eq] at e <;> obtain ⟨rfl,rfl⟩ := e
  case logical_axiom ax =>
    have := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.logicalTag ax
    omega
  case modus_ponens => omega
  case theory_axiom => omega
  case forall_generalization D =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨_,hp,hu,rfl⟩|⟨no,_⟩|⟨no,_⟩
    · rw [Formula.forallFreeTop,formula,join_eq,join_eq] at hp
      rw [he,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl,rfl⟩ := hp
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun _ => ⟨rfl,rfl⟩,fun e => by omega⟩,(generalize_iff _).mpr rfl,fun e => by omega⟩
    all_goals cases no
  case free_strengthening D =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨no,_⟩|⟨_,hp,hu,rfl,rfl⟩|⟨no,_⟩
    · cases no
    · rw [join_eq] at hp
      rw [he,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl⟩ := hp
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun e => by omega,fun _ => rfl⟩,(strengthen_iff _).mpr rfl,fun e => by omega⟩
    · cases no
  case free_substitution D σ =>
    obtain ⟨b,he⟩ := Q5Bounds.Q5.Lower.MatrixEval.RejectPath.header D
    rcases read with ⟨no,_⟩|⟨no,_⟩|⟨_,hp,hu⟩
    · cases no
    · cases no
    · rw [join_eq] at hp
      rw [he,join_eq,join_eq,join_eq] at hu
      obtain ⟨rfl,rfl⟩ := hp
      obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := hu
      exact ⟨⟨fun e => by omega,fun e => by omega⟩,
        (substitute_iff _ σ).mpr rfl,fun _ => array_of σ⟩

theorem safe : Safe T bad := by
  intro G b D L ρ node fields hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,no⟩ := (bad_iff ρ).mp hit
  obtain ⟨shape,ok⟩ := good_node D (node.symm.trans fields) read
  exact no.elim (fun x => x shape) (no_miss ok)

def combined : P := .either Inst.combined (report bad)

theorem combined_safe : Rejector T combined := Inst.combined_safe.either (rejector safe)

theorem depth : Q5Bounds.Frontend.Uniform.testDepth (report bad) = 42 := rfl

theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,Inst.combined_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
