import Q5Bounds.Q5.Lower.Frontend.CodePatchFilter

/-! # A set containing the old graph and the new pair

The separating domain is the union of {g,{p}}. Only the two inclusions
are used. The spare parameter of the separation instance is set to w.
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

open Atoms.Equation (join joinIn)

structure Basis (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  sets : Order.closed n (PureZFCore.sentence .union) ∈ Γ
  sep : Order.closed n (RawSeparate.sepF P) ∈ Γ

theorem Basis.push (k : Basis Γ) (u : HF.Formula n) : Basis (u :: Γ) :=
  ⟨k.env.push u,.tail _ k.sets,.tail _ k.sep⟩

theorem Basis.fresh (k : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨k.env.fresh,List.mem_map_of_mem (f:=rename Fin.succ) k.sets,
    List.mem_map_of_mem (f:=rename Fin.succ) k.sep⟩

theorem Basis.next (k : Basis Γ) (u : HF.Formula (n+1)) :
    Basis (u :: Γ.map (rename Fin.succ)) := k.fresh.push u

theorem Basis.union (k : Basis Γ) (C : Fin n) : Pf Γ (ex (join C.succ 0)) 2 := by
  have t : Deriv Γ (.all (ex (join 1 0))) 0 0 := .hyp k.sets
  exact (t.allE C).enlarge (of_decide_eq_true rfl) le_rfl

theorem Basis.separation (k : Basis Γ) (p g v A w : Fin n) :
    Pf Γ (separate p g v A) 10 := by
  have t : Deriv Γ (.all (.all (.all (.all (.all (separate 1 2 3 0)))))) 0 0 := .hyp k.sep
  apply (((((t.allE w).allE v).allE g).allE p).allE A).enlarge _ le_rfl
  simp only [price,depth_rename,depth,sepDepth,K,cap]
  decide

theorem inUnion (u : Pf Γ (join C A) 0) (l : Pf Γ (.mem x C) 80)
    (r : Pf Γ (.mem q x) 80) : Pf Γ (.mem q A) 117 := by
  have t : Pf Γ (andF ((HF.Formula.mem q A).imp (joinIn C q))
      ((joinIn C q).imp (.mem q A))) 2 :=
    (u.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  have j : Pf Γ (joinIn C q) 116 :=
    Deriv.exI x (l.andI r (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact ap (t.right (of_decide_eq_true rfl)) j

theorem cover (u : Pf Γ (join C A) 0) (l : Pf Γ (.mem g C) 80) :
    Pf Γ (covers g A) 123 := by
  let m := HF.Formula.mem 0 g.succ
  have d := inUnion (C:=C.succ) (A:=A.succ) (q:=0) (x:=g.succ)
    (AddSeed.raise m u) (AddSeed.raise m l) (get List.mem_cons_self)
  exact d.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Patch
end
