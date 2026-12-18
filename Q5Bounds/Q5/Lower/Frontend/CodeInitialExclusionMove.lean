import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData

/-! # Applying a registered move to the two actual tuples

Specialize both blocks in their original slot order. Repetitions in the
tuples are allowed, including the two fixed parameters of the last test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open Force (Pf get ap pad)
open Measure.Pinned (registered emptyProof)
open SetArithmetic (rename)
open private Clause.keep Clause.slot Clause.block Clause.depth_block Clause.each
  Clause.depth_each Clause.extend Clause.at_keep Clause.at_slot Clause.moveLaw
  from Q5Bounds.Q5.Lower.GraphClauses
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
variable {n k r d : Nat} {Γ : List (HF.Formula n)} {E : Fin n}

private theorem useBlock {f : Fin r → Fin n} {P : HF.Formula (r+k)}
    (h : Pf Γ (rename f (Clause.block k P)) d)
    (sz : depth P + k ≤ 1000) (σ : Fin k → Fin n) :
    Pf Γ (rename (Clause.extend f k σ) P) (d+2*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Clause.block] at h
    have prev := ih (P:=.all P) h (by rw [depth]; omega) (σ ∘ Fin.succ)
    rw [Clause.extend]
    exact pad (prev.specialise (σ 0) (capGap (by rw [depth]; omega))) (by omega)

private theorem pack {f : Fin r → Fin n} {F : Fin k → HF.Formula r}
    (sz : depth (Clause.each F) ≤ 1000)
    (rows : ∀ i, Pf Γ (rename f (F i)) d) :
    Pf Γ (rename f (Clause.each F)) (d+2+24*k) := by
  induction k with
  | zero => exact pad (emptyProof Γ) (by omega)
  | succ k ih =>
    have b := capGap (p:=rename f (Clause.each F)) (by rwa [depth_rename])
    rw [Clause.each,Line.rename_and] at b ⊢
    rw [Clause.each,depth_and] at sz
    have tail := ih (F:=F ∘ Fin.succ) (by omega) (fun i => rows i.succ)
    exact pad ((rows 0).andI tail b) (by omega)

theorem tuple {P : HF.Formula k} {x y : Fin k → Fin n}
    (size : depth P ≤ 580) (arity : k ≤ 6)
    (law : Pf Γ (registered E (.move P)) 0)
    (edges : ∀ i, Pf Γ (entry E (x i) (y i)) d)
    (h : Pf Γ (rename x P) d) : Pf Γ (rename y P) (d+200) := by
  let e := Clause.keep (k:=1+k) k (Clause.keep (k:=1) k 0)
  let l := Clause.keep (k:=1+k) k ∘ Clause.slot (k:=1) k
  let r := Clause.slot (k:=1+k) k
  let F := fun i => entry e (l i) (r i)
  let Q := andF ((rename l P).imp (rename r P)) ((rename r P).imp (rename l P))
  let B := (Clause.each F).imp Q
  let g := Clause.extend (fun _ : Fin 1 => E) k x
  let u := Clause.extend g k y
  have z : depth (Clause.block (k:=1) k (Clause.block k B)) ≤ 650 :=
    (Clause.depth_law (.move P)).trans (show depth P + 5*k + 40 ≤ 650 by omega)
  rw [Clause.depth_block] at z
  have first := useBlock (P:=Clause.block k B) (f:=fun _ : Fin 1 => E)
    law (by omega) x
  rw [Clause.depth_block] at z
  have both := useBlock (P:=B) first (by omega) y
  have a : u ∘ l = x := by
    funext i
    simp only [u,l,g,Function.comp_apply,Clause.at_keep,Clause.at_slot]
  have b : u ∘ r = y := funext (Clause.at_slot g y)
  have key : u e = E := by simp only [u,g,e,Clause.at_keep]
  have depthB : depth (Clause.each F) ≤ 1000 := by
    unfold B at z
    rw [depth] at z
    omega
  have inputs := pack (Γ:=Γ) (f:=u) (d:=d) depthB (by
    intro i
    unfold F
    rw [Line.Ground.renameEntry,key,← Function.comp_apply (f:=u) (g:=l),
      ← Function.comp_apply (f:=u) (g:=r),a,b]
    exact edges i)
  change Pf Γ (rename u B) _ at both
  unfold B Q at both
  rw [rename,Line.rename_and,rename,rename,Line.rename_comp,Line.rename_comp,a,b] at both
  have out := (ap both inputs).left (capGap (by
    simp only [depth_and,depth,depth_rename]; omega))
  exact pad (ap out h) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
