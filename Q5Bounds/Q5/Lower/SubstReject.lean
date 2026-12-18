import Q5Bounds.Q5.Lower.RecoverUnannotated
import Q5Bounds.Q5.Lower.SubstClosure

/-! # Rejection of ill-scoped expressions and invalid logical substitutions -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term)
open Coding (pair)
variable {L f p k u : Nat} {T : Theory lang}

def want (a b z w p k u t r x y : Nat) : Prop :=
  (r = 1 ∧ t = 0 ∧ x = p ∧ y = p) ∨
  ((k = 20 ∨ k = 23) ∧ r = 0 ∧ t = 0 ∧ x = u ∧ y = u) ∨
  (r = 1 ∧ t = u ∧
    ((k = 20 ∧ p = join 7 (join (join 9 x) y)) ∨ (k = 23 ∧ p = join 7 (join y (join 10 x))))) ∨
  (k = 25 ∧ p = join 7 (join (join 3 (join a b)) (join 7 (join z w))) ∧
    ((r = 0 ∧ t = 0 ∧ x = y ∧ (x = a ∨ x = b)) ∨
     (r = 1 ∧ x = u ∧ ((t = a ∧ y = z) ∨ (t = b ∧ y = w)))))

def request (p k u t r x y : Nat) : Prop := ∃ a b z w, want a b z w p k u t r x y

/-- `r` selects either term or formula membership in the substitution table. -/
def required (f p k u : Nat) : Prop :=
  ∀ t r x y, request p k u t r x y →
    (if r = 0 then Terms f t else Forms f t) 0 x y

theorem request_of_ok (scope : Forms f 0 0 p p) (ok : Check f p k u) :
    required f p k u := by
  rintro t r x y ⟨a,b,z,w,req⟩
  rcases req with ⟨rfl,rfl,rfl,rfl⟩ | ⟨e,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,alt⟩ |
    ⟨e,eq,alt⟩
  · exact scope
  · rcases e with e|e
    · exact (ok.1 e).1
    · exact (ok.2.1 e).1
  · rcases alt with ⟨e,h⟩|⟨e,h⟩
    · obtain ⟨_,i,j,g,s⟩ := ok.1 e
      have same := g.symm.trans h
      simp only [join_eq] at same
      rw [← same.2.1.2,← same.2.2]
      exact s
    · obtain ⟨_,i,j,g,s⟩ := ok.2.1 e
      have same := g.symm.trans h
      simp only [join_eq] at same
      rw [← same.2.2.2,← same.2.1]
      exact s
  · obtain ⟨a',b',z',w',g,ta,tb,fz,fw⟩ := ok.2.2 e
    have same := g.symm.trans eq
    simp only [join_eq] at same
    obtain ⟨_,⟨_,rfl,rfl⟩,_,rfl,rfl⟩ := same
    rcases alt with ⟨rfl,rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ta
    · exact tb
    · exact fz
    · exact fw

def ask : P :=
  let a := E.var 23
  let b := E.var 24
  let z := E.var 25
  let w := E.var 26
  let p := E.var 10
  let k := E.var 7
  let u := E.var 8
  let t := E.var 12
  let r := E.var 22
  let x := E.var 13
  let y := E.var 21
  let j := fun (u v : E) => pair u v
  let imp := fun u v => j (.lit 7) (j u v)
  let kind := fun i => P.eq r (.lit i)
  let tag := fun i => P.eq k (.lit i)
  let zero := P.eq t (.lit 0)
  .either (.both (kind 1) (.both zero (.both (.eq x p) (.eq y p)))) <|
  .either (.both (.either (tag 20) (tag 23)) (.both (kind 0) (.both zero (.both (.eq x u) (.eq y u))))) <|
  .either (.both (kind 1) (.both (.eq t u)
    (.either (.both (tag 20) (.eq p (imp (j (.lit 9) x) y)))
      (.both (tag 23) (.eq p (imp y (j (.lit 10) x))))))) <|
  .both (tag 25) (.both (.eq p (imp (j (.lit 3) (j a b)) (imp z w)))
    (.either (.both (kind 0) (.both zero (.both (.eq x y) (.either (.eq x a) (.eq x b)))))
      (.both (kind 1) (.both (.eq x u)
        (.either (.both (.eq t a) (.eq y z)) (.both (.eq t b) (.eq y w)))))))

def probe : P :=
  .both ask (.either (.both (.eq (.var 22) (.lit 0)) (missing 0))
    (.both (.eq (.var 22) (.lit 1)) (missing 1)))

theorem probe_iff (ρ : Nat → Nat) :
    probe.limited L ρ ↔
    want (ρ 23) (ρ 24) (ρ 25) (ρ 26) (ρ 10) (ρ 7) (ρ 8) (ρ 12) (ρ 22) (ρ 13) (ρ 21) ∧
    ((ρ 22 = 0 ∧ Absent L (ρ 9) (ρ 12) 0 (ρ 13) (ρ 21)) ∨
     (ρ 22 = 1 ∧ Absent L (ρ 9) (ρ 12) 1 (ρ 13) (ρ 21))) :=
  and_congr Iff.rfl (or_congr (and_congr Iff.rfl (missing_iff ρ 0))
    (and_congr Iff.rfl (missing_iff ρ 1)))

def bad : P :=
  .ex 9 <| .ex 10 <| .both (.eq (.var 6) (pair (E.var 9) (.var 10))) <|
  .ex 12 <| .ex 22 <| .ex 13 <| .ex 21 <| .ex 23 <| .ex 24 <| .ex 25 <| .ex 26 probe

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ∃ f, f < L ∧ ∃ p, p < L ∧ ρ 6 = join f p ∧
    ∃ t, t < L ∧ ∃ r, r < L ∧ ∃ x, x < L ∧ ∃ y, y < L ∧
    ∃ a, a < L ∧ ∃ b, b < L ∧ ∃ z, z < L ∧ ∃ w, w < L ∧
    want a b z w p (ρ 7) (ρ 8) t r x y ∧
    ((r = 0 ∧ Absent L f t 0 x y) ∨ (r = 1 ∧ Absent L f t 1 x y)) := by
  let env := fun f p t r x y a b z w =>
    extend (extend (extend (extend (extend (extend (extend (extend (extend
      (extend ρ 9 f) 10 p) 12 t) 22 r) 13 x) 21 y) 23 a) 24 b) 25 z) 26 w
  change (∃ f, f < L ∧ ∃ p, p < L ∧ ρ 6 = join f p ∧
    ∃ t, t < L ∧ ∃ r, r < L ∧ ∃ x, x < L ∧ ∃ y, y < L ∧
    ∃ a, a < L ∧ ∃ b, b < L ∧ ∃ z, z < L ∧ ∃ w, w < L ∧
    probe.limited L (env f p t r x y a b z w)) ↔ _
  simp only [probe_iff]
  rfl

theorem no_report {ρ : Nat → Nat} (e : ρ 6 = join f p) (ok : required f p (ρ 7) (ρ 8)) :
    ¬ bad.limited L ρ := by
  intro s
  obtain ⟨f',_,p',_,g,t,_,r,_,x,_,y,_,a,_,b,_,z,_,w,_,req,h⟩ := (bad_iff ρ).mp s
  obtain ⟨rfl,rfl⟩ := join_eq.mp (e.symm.trans g)
  have seen := ok t r x y ⟨a,b,z,w,req⟩
  rcases h with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact absent_term seen m
  · exact absent_form seen m

theorem safe : Safe T bad := by
  intro G b D L ρ node fields
  have eq := node.symm.trans fields
  rw [ProofCode.tree.eq_def,join_eq] at eq
  apply no_report eq.1.symm
  apply request_of_ok (formula_iff.mpr ⟨b,rfl⟩)
  cases D <;> simp only [join_eq] at eq
  case logical_axiom ax =>
    rw [← eq.2.1,← eq.2.2]
    exact checked ax
  all_goals exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega⟩

theorem rejector : Rejector T (report bad) := RejectPath.rejector safe

theorem depth : Q5Bounds.Frontend.Uniform.testDepth (report bad) = 42 := rfl

/-- A single verifier includes the root, rule shape, term scope,
formula scope and the full substitutions for the three annotated tags. -/
def combined : P := .either RejectChecks.plain (report bad)

theorem combined_safe : Rejector T combined := RejectChecks.plain_safe.either rejector
theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,RejectChecks.plain_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Inst
