import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeEdge
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct

/-! # From a native link to the child branch of a search row

The two tests receive the same shape and marked operand under the
actual extension of the row. Only the nested test adds pair witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

open MP.Witness.Reach (Base marked num)
variable {L Z X w h : Fin n} {p : MatrixEval.P}

structure Field (Γ : List (HF.Formula n)) (L l M w i y h k v : Fin n) : Prop where
  node : Small Γ L i 0
  ny : Pf Γ (number y) 0
  nh : Pf Γ (number h) 0
  nk : Pf Γ (number k) 0
  nv : Pf Γ (number v) 0
  shape : Pf Γ (Recognize.shape i h k v) 0
  mark : Pf Γ (DecoderArithmetic.Path.point y l M w) 0

theorem Field.map {f : Fin n → Fin m} (u : Field Γ L l M w i y h k v)
    (c : Force.extend f Γ Δ) : Field Δ (f L) (f l) (f M) (f w) (f i) (f y) (f h) (f k) (f v) := by
  have r := carry c u.shape
  rw [Rejection.renameShape] at r
  exact ⟨u.node.map c,num c u.ny,num c u.nh,num c u.nk,num c u.nv,r,marked c u.mark⟩

theorem descent (A : Base Γ) (a : Local p)
    (direct : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i y h k v, Field Δ (g L) (g l) (g M) (g w) i y h k v →
      (Pf Δ (Native.tag k 29) 0 ∨ Pf Δ (Native.tag k 30) 0) → Pf Δ (.eq v y) 0 →
      Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) (2^236))
    (nested : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i y h k v, Field Δ (g L) (g l) (g M) (g w) i y h k v →
      ∀ x z, Pf Δ (number x) 0 → Pf Δ (number z) 0 → Pf Δ (Native.pair v x z) 0 →
      ((Pf Δ (Native.tag k 28) 0 ∧ (Pf Δ (.eq x y) 0 ∨ Pf Δ (.eq z y) 0)) ∨
        (Pf Δ (Native.tag k 31) 0 ∧ Pf Δ (.eq z y) 0)) →
      Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) (2^236)) :
    Descent Γ p L Z X l D M w (2^237) := by
  intro m Δ g c i y small ny link mark
  have bound := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have cost : price (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i)+64 ≤ Strong.K := by
    unfold price Strong.K
    omega
  refine pad (nativeRead (d:=2^236+3000) link cost ?_) (by decide)
  intro m' Θ f e h k v nh nk nv shape edge
  have row : Field Θ (f (g L)) (f (g l)) (f (g M)) (f (g w)) (f i) (f y) h k v :=
    ⟨small.map e,num e ny,nh,nk,nv,shape,marked e mark⟩
  refine nativeEdge ((A.eq.map c).map e) edge (Native.lifted cost) ?_ ?_
  · intro _ Λ u j tag eq
    rw [turnMap,turnMap]
    exact direct (Force.comp (Force.comp c e) j) _ _ _ _ _ (row.map j) tag eq
  · intro _ Λ u j x z nx nz pair sides
    rw [turnMap,turnMap]
    exact nested (Force.comp (Force.comp c e) j) _ _ _ _ _ (row.map j) x z nx nz pair sides

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
