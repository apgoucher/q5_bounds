import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFoundation
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionAccept

/-! # One row of a solution, at one ground index

The sequence name is shared. The prefix, value and condition witnessing
one row can vary with the index and the condition being answered.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open Force (Pf Site pad ap)
open DC.First
open Q5Bounds.Choice (seqFormula solution)
open HeadForcing.Dependent (History Link atIndex nextLaw runLaw)
open HeadForcing.Dependent.Transition (forceBoth forceEx)

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q t R X u i s y : Fin n}

def agrees : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 3 1 0) (entry 2 1 0))))

structure RowAt (Γ : List (HF.Formula n)) (w : Site n) (q R X u i s y : Fin n) : Prop where
  hist : Pf Γ (History w q i X s) (2^249)
  common : Pf Γ (tr q w.carrier w.order (three u s i) agrees) (2^249)
  value : Pf Γ (Link w q u i y) (2^249)
  transition : Pf Γ (Link w q R s y) (2^249)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem present {σ : Fin 7 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (row : RowAt Γ w q (σ 4) (σ 5) (σ 3) (σ 2) (σ 1) (σ 0)) :
    Pf Γ (tr q w.carrier w.order σ atIndex) (2^249+4800) := by
  unfold atIndex
  refine forceBoth (P:=seqFormula (1:Fin 7) 2 5) (S:=andF (rename (three 3 1 2) agrees) (andF (entry 3 2 0) (entry 4 1 0)))  (d:=2^249) (e:=2^249+3200) A O vq (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [show seqFormula (1:Fin 7) 2 5 = rename (three 1 2 5) (seqFormula 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.hist
  refine forceBoth (P:=rename (three (3:Fin 7) 1 2) agrees) (S:=andF (entry 3 2 0) (entry 4 1 0))  (d:=2^249) (e:=2^249+1600) A O vq (.inl (.every .arrow)) .arrow (by decide +kernel) ?_ ?_
  · rw [reindex,SetArithmetic.three_map]
    exact row.common
  refine forceBoth (P:=entry (3:Fin 7) 2 0) (S:=entry 4 1 0)  (d:=2^249) (e:=2^249) A O vq (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [show entry (3:Fin 7) 2 0 = rename (three 3 2 0) (entry 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.value
  · rw [show entry (4:Fin 7) 1 0 = rename (three 4 1 0) (entry 0 1 2) by rfl,
      reindex,SetArithmetic.three_map]
    exact row.transition

theorem RowAt.emit (row : RowAt Γ w q R X u i s y) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512) (t : Fin n) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (Fin.cases u (three R X t)))
      (ex (ex atIndex))) (2^249+7800) := by
  refine forceEx (φ:=ex atIndex) (d:=2^249+6300) (i:=s) O vq .arrow (by decide +kernel) ?_
  refine forceEx (φ:=atIndex) (d:=2^249+4800) (i:=y) O vq .arrow (by decide +kernel) ?_
  exact present A O vq row

theorem emitSolution (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (hist : Pf Γ (History w q t X u) (2^249))
    (rows : Pf Γ (tr q w.carrier w.order (Fin.cases u (three R X t)) nextLaw) (2^249+2^248)) :
    Pf Γ (tr q w.carrier w.order (three R X t) solution) (2^250) := by
  refine pad (forceEx (i:=u) (φ:=runLaw) (d:=2^249+2^248+1600)
    O vq .arrow (by decide +kernel) ?_) (by decide)
  refine forceBoth (d:=2^249) (P:=seqFormula (0:Fin 4) 3 2) (S:=nextLaw)
    A O vq (.inl .arrow) (.every .arrow) (by decide +kernel) ?_ rows
  rw [show seqFormula (0:Fin 4) 3 2 = rename (three 0 3 2) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact hist

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
