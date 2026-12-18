import Q5Bounds.Q5.Lower.Frontend.CodePatchKey
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation

/-! # One separation test for graph updates

In the five slots of P the candidate is followed by the new pair code,
the old graph, the key and a spare parameter. The source set of the
separation is a separate argument in RawSeparate.sepF.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def eligible (q p g v : Fin n) : HF.Formula n :=
  .imp (neg (.eq q p)) (andF (.mem q g) (neg (key v q)))

def P : HF.Formula 5 := eligible 0 1 2 3

theorem small : depth P ≤ 100 := by decide +kernel

def target (q p g v A : Fin n) := andF (.mem q A) (eligible q p g v)

def test (q p g v A h : Fin n) :=
  andF ((HF.Formula.mem q h).imp (target q p g v A))
    ((target q p g v A).imp (.mem q h))

def selected (p g v A h : Fin n) : HF.Formula n :=
  .all (test 0 p.succ g.succ v.succ A.succ h.succ)

def separate (p g v A : Fin n) := ex (selected p.succ g.succ v.succ A.succ 0)

theorem shape : RawSeparate.sepF P =
    Atoms.Equation.closeFive (separate 1 2 3 0) := rfl

theorem sepDepth (p g v A : Fin n) : depth (separate p g v A) = 18 := rfl

def covers (g A : Fin n) : HF.Formula n := .all (.imp (.mem 0 g.succ) (.mem 0 A.succ))

structure State (Γ : List (HF.Formula n)) (g v w p A h : Fin n) : Prop where
  env : Env Γ
  func : Pf Γ (functional g) 0
  code : Pf Γ (ordered v w p) 24
  point : Pf Γ (.mem p A) 117
  prior : Pf Γ (covers g A) 123
  spec : Pf Γ (selected p g v A h) 0

theorem State.push (k : State Γ g v w p A h) (u : HF.Formula n) :
    State (u :: Γ) g v w p A h :=
  ⟨k.env.push u, extra u k.func, extra u k.code, extra u k.point,
    extra u k.prior, extra u k.spec⟩

theorem State.fresh (k : State Γ g v w p A h) :
    State (Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ h.succ :=
  ⟨k.env.fresh, k.func.subst Fin.succ, k.code.subst Fin.succ, k.point.subst Fin.succ,
    k.prior.subst Fin.succ, k.spec.subst Fin.succ⟩

theorem State.next (k : State Γ g v w p A h) (u : HF.Formula (n+1)) :
    State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ h.succ :=
  k.fresh.push u

theorem State.atPoint (k : State Γ g v w p A h) (q : Fin n) :
    Pf Γ (test q p g v A h) 2 :=
  (k.spec.allE q).enlarge (of_decide_eq_true rfl) le_rfl

theorem State.read (k : State Γ g v w p A h) (m : Pf Γ (.mem q h) 24) :
    Pf Γ (eligible q p g v) 51 :=
  (ap ((k.atPoint q).left (of_decide_eq_true rfl)) m).right (of_decide_eq_true rfl)

theorem State.write (k : State Γ g v w p A h) (m : Pf Γ (.mem q A) 126)
    (u : Pf Γ (eligible q p g v) 246) : Pf Γ (.mem q h) 271 :=
  ap ((k.atPoint q).right (of_decide_eq_true rfl)) (m.andI u (of_decide_eq_true rfl))

theorem State.original (k : State Γ g v w p A h) (m : Pf Γ (.mem q g) 24) :
    Pf Γ (.mem q A) 126 := by
  have r : Pf Γ (.imp (.mem q g) (.mem q A)) 125 :=
    (k.prior.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap r m

end Q5Bounds.Frontend.SetProof.Patch
end
