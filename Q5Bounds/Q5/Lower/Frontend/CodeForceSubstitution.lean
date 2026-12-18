import Q5Bounds.Q5.Lower.Frontend.CodeForceMember
import Q5Bounds.Q5.Lower.Frontend.CodeForceCongruence

/-! # Substitution at a site supporting the ground induction argument

The same equality expansion, reflexivity and transitivity suffice for
both Foundation and substitution. No separate axiom of congruence of
forced membership is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

private theorem symmetric (a : Data Γ w) (v : Pf Γ (valid w p) (T+64)) (x y : Fin n) :
    Pf Γ ((eqAt w p x y).imp (eqAt w p y x)) (2^248) := by
  let D := eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ g)
  have b : Pf D (eqAt w p y x) T :=
    (a.map i).symmetry (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (v.cut b.impI).enlarge _ (by decide)
  have r := eqDepth w p x y
  have t := eqDepth w p y x
  simp only [price,valid,depth,K]; omega

private theorem membership (a : Data Γ w) (v : Pf Γ (valid w p) (T+64)) (x y z t : Fin n) :
    Pf Γ ((eqAt w p x y).imp ((eqAt w p z t).imp
      ((memAt w p x z).imp (memAt w p y t)))) (2^248) := by
  let D := memAt w p x z :: eqAt w p z t :: eqAt w p x y :: valid w p :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have b : Pf D (memAt w p y t) (T+630) :=
    (a.map i).member (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  apply (v.cut b.impI.impI.impI).enlarge _ (by decide)
  have r := eqDepth w p x y
  have s := eqDepth w p z t
  have u : depth (memAt w p x z) ≤ 86 := Atoms.Mem.memDepth ..
  have w' : depth (memAt w p y t) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,valid,depth,K]; omega

theorem Data.congruence (a : Data Γ w) : Force.Congruence Γ w := by
  intro m Δ f i
  have b := a.map i
  constructor
  · intro p x v _
    exact pad (ap (b.here.refl p x) v) (by decide)
  · intro p x y v _ _
    exact symmetric b v x y
  · intro p x y z v _ _ _
    exact pad (ap (b.here.trans p x y z) v) (by decide)
  · intro p x y z t v _ _ _ _
    exact membership b v x y z t

end Q5Bounds.Frontend.SetProof.Foundation
end
