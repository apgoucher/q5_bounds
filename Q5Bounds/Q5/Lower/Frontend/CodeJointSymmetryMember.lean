import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryBase

/-! # Membership transfer from equality and activity

Assume a denial below the matched condition q and lift this extension
to p. The source membership supplies a further refinement and an
active child equal to the queried name. Lift that refinement back,
then lift the live child as a new slot. Transfer equality and activity
at the matched conditions to contradict the denial.

Each of the two condition lifts and the one name lift adds 2^218.
The liveness and activity receipts are discharged by cut, so their
heights are combined by maximum. This keeps the total below 33*T. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename two)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q u x y z : Fin n}
    {σ τ : Fin r → Fin n} {R : Relation}
attribute [local irreducible] Force.tr

private theorem fromChild (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w q) 512)
    (c : Pf Γ (Atoms.EqLogic.active w q y z) (32*T+1))
    (e : Pf Γ (eqAt w q x y) (32*T+1)) : Pf Γ (memAt w q x z) (32*T+800) := by
  let C := Atoms.EqLogic.active w q y z
  have i := addContext Γ C
  have h : Pf (C :: Γ) C Decide.H := get List.mem_cons_self
  have t := Decide.assignChild (A.map i) (carryValid i v) h (carryEq i e)
  apply (c.cut t).enlarge _ (by decide)
  have a := Atoms.EqLogic.activeDepth w q y z
  have b : depth (memAt w q x z) ≤ 86 := Atoms.Mem.memDepth ..
  change max (max K (price (C.imp (memAt w q x z)))) K ≤ K
  simp only [price,C,depth,K]; omega

private theorem atSlots (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r) :
    Pf Γ ((eqAt w p (σ i) (σ j)).imp (eqAt w q (τ i) (τ j))) (32*T) := by
  have h := k.eq a i j
  unfold eqAt tr
  unfold tr at h
  exact h

private theorem matched (k : Incidence R) (i j : Fin r)
    (a : R Γ w p q (Fin.cases x σ) (Fin.cases y τ))
    (c : Pf Γ (Atoms.EqLogic.active w p x (σ j)) 512)
    (e : Pf Γ (eqAt w p (σ i) x) 512) :
    Pf Γ (memAt w q (τ i) (τ j)) (32*T+800) := by
  have b := ap (k.active a 0 j.succ) c
  have f := ap (atSlots k a i.succ 0) e
  exact fromChild (k.data a) (k.validity (k.flip a)) b f

private theorem againstDenial (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w q) 512) (l : Pf Γ (edge w q u) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p x (σ j)) 512)
    (e : Pf Γ (eqAt w p (σ i) x) 512)
    (no : Pf Γ (notMem w u (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+2^218+900) := by
  have lx := k.closed a (sameContext Γ) p (σ j) x (k.validity a) (k.live a j) c
  let C := named w x
  have h := addContext Γ C
  have name : Pf (C :: Γ) C 512 := get List.mem_cons_self
  have b := k.name (X:=.bot) (d:=32*T+805) (k.reindex (k.flip a) h) name
    (of_decide_eq_true rfl) (by decide) (by
      intro m Δ f t y ly b
      have g := comp h t
      have r := matched k i j (k.flip b) (carryActive g c) (carryEq g e)
      exact denyMem (carryValid g v) (carryEdge g l) (carryNotMem g no) r)
  exact (lx.cut b).enlarge (of_decide_eq_true rfl) (by decide)

private theorem liftWitness (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w u) 512) (l : Pf Γ (edge w u p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w u x (σ j)) 512)
    (e : Pf Γ (eqAt w u (σ i) x) 512)
    (no : Pf Γ (notMem w q (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+2*2^218+900) := by
  refine k.below (X:=.bot) (d:=32*T+2^218+900) (k.flip a) v l (of_decide_eq_true rfl) (by decide) ?_
  intro m Δ f t y vy yq b
  exact againstDenial k (k.flip b) i j vy yq (carryActive t c) (carryEq t e)
    (carryNotMem t no)

private theorem denyTransfer (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (v : Pf Γ (Force.valid w u) 512) (l : Pf Γ (edge w u q) 512)
    (mem : Pf Γ (memAt w p (σ i) (σ j)) 0)
    (no : Pf Γ (notMem w u (τ i) (τ j)) 512) :
    Pf Γ .bot (32*T+3*2^218+1060) := by
  refine k.below (X:=.bot) (d:=32*T+2*2^218+1060) a v l (of_decide_eq_true rfl) (by decide) ?_
  intro m Δ f t y vy yp b
  refine Foundation.witness (k:=32*T+2*2^218+900)
    (Foundation.carryMem t mem) vy yp ?_
  intro n Θ g h z x vz zy c e
  have n₀ := carryNotMem (comp t h) no
  exact liftWitness k (k.reindex b h) i j vz zy c e n₀

private theorem transferMem (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r)
    (mem : Pf Γ (memAt w p (σ i) (σ j)) 0) :
    Pf Γ (memAt w q (τ i) (τ j)) (32*T+3*2^218+1076) := by
  refine Decide.regular (σ:=two (τ i) (τ j)) (d:=32*T+3*2^218+1060)
    (k.data a) (k.validity (k.flip a)) (.mem 0 1) (by decide) ?_
  intro m Δ f t y vy yq no
  rw [SetArithmetic.two_map] at no
  exact denyTransfer k (k.reindex a t) i j vy yq (Foundation.carryMem t mem) no

theorem Incidence.member (k : Incidence R) (a : R Γ w p q σ τ) (i j : Fin r) :
    Pf Γ ((tr w p σ (.mem i j)).imp (tr w q τ (.mem i j))) (33*T) := by
  let U := memAt w p (σ i) (σ j)
  let V := memAt w q (τ i) (τ j)
  have h : Force.extend id Γ (U :: Γ) := addContext Γ U
  have b := transferMem k (k.reindex a h) i j (get List.mem_cons_self)
  have e : Pf Γ (U.imp V) (33*T) := by
    apply b.impI.enlarge _ (by decide)
    have u : depth U ≤ 86 := Atoms.Mem.memDepth ..
    have v : depth V ≤ 86 := Atoms.Mem.memDepth ..
    change max K (price (U.imp V)) ≤ K
    rw [price,depth]; unfold K; omega
  unfold U V memAt tr at e
  unfold tr
  exact e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
