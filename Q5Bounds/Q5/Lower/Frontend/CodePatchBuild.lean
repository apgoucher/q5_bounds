import Q5Bounds.Q5.Lower.Frontend.CodePatchFunctional
import Q5Bounds.Q5.Lower.Frontend.CodePatchBound

/-! # Opening and closing the five set witnesses

Select the new graph inside the union of the old graph and the singleton
of the new code. Discharge the graph, union, doubleton, singleton and
ordered pair witnesses in that order.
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

open Atoms.Equation (join)

private theorem room (g v w : Fin n) : price (patch g v w) + 64 ≤ K := by
  rw [price, AddAdvance.patchDepth]
  decide

private theorem Basis.atBound (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (m : Pf Γ (.mem p A) 117) (c : Pf Γ (covers g A) 123) :
    Pf Γ (patch g v w) 655 := by
  let u := selected p.succ g.succ v.succ A.succ 0
  have s : State (u :: Γ.map (rename Fin.succ)) g.succ v.succ w.succ p.succ A.succ 0 :=
    ⟨k.env.next u,AddSeed.raise u f,AddSeed.raise u d,AddSeed.raise u m,AddSeed.raise u c,
     get List.mem_cons_self⟩
  have z : price (patch g v w) ≤ K := (Nat.le_add_right _ _).trans (room g v w)
  have a := Deriv.exFresh (p:=patched g.succ v.succ w.succ 0) s.finish z
  exact Deriv.exE (p:=u) (q:=patch g v w) (k.separation p g v A w) a
    (by change price (separate p g v A) + 64 ≤ K; rw [price,sepDepth]; decide) (room g v w)

private theorem Basis.atBoth (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (l : Pf Γ (doubleton p p S) 48)
    (r : Pf Γ (doubleton g S C) 48) : Pf Γ (patch g v w) 703 := by
  let u := join C.succ 0
  let Δ := u :: Γ.map (rename Fin.succ)
  have t : Pf Δ u 0 := get List.mem_cons_self
  have m := inUnion (x:=S.succ) (q:=p.succ) t
    (AddSeed.raise u (k.env.rightMem r)) (AddSeed.raise u (k.env.rightMem l))
  have c := cover (g:=g.succ) t (AddSeed.raise u (leftMem k.env r))
  have a := (k.next u).atBound (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (AddSeed.raise u f) (AddSeed.raise u d) m c
  exact Deriv.exE (p:=u) (q:=patch g v w) (k.union C) a (of_decide_eq_true rfl) (room g v w)

private theorem Basis.atSingle (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) (l : Pf Γ (doubleton p p S) 48) :
    Pf Γ (patch g v w) 751 := by
  let u := doubleton g.succ S.succ 0
  have a := (k.next u).atBoth (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (S:=S.succ) (C:=0) (AddSeed.raise u f) (AddSeed.raise u d)
    (AddSeed.raise u l) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (AddSeed.make k.env.pair g S) a
    (of_decide_eq_true rfl) (room g v w)

private theorem Basis.atCode (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (d : Pf Γ (ordered v w p) 24) : Pf Γ (patch g v w) 799 := by
  let u := doubleton p.succ p.succ 0
  have a := (k.next u).atSingle (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=p.succ)
    (S:=0) (AddSeed.raise u f) (AddSeed.raise u d) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (AddSeed.make k.env.pair p p) a
    (of_decide_eq_true rfl) (room g v w)

theorem Basis.build (k : Basis Γ) (f : Pf Γ (functional g) 0)
    (v w : Fin n) : Pf Γ (patch g v w) 847 := by
  let u := ordered v.succ w.succ 0
  have a := (k.next u).atCode (g:=g.succ) (v:=v.succ) (w:=w.succ) (p:=0)
    (AddSeed.raise u f) (get List.mem_cons_self)
  exact Deriv.exE (p:=u) (q:=patch g v w) (makePairs k.env.pair v w) a
    (of_decide_eq_true rfl) (room g v w)

end Q5Bounds.Frontend.SetProof.Patch
end
