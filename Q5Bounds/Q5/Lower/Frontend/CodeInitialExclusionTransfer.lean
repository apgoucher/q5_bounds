import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMove
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFormula

/-! # Moving a three-argument assertion in the forcing language

The six raw graph edges are for the head, the two parts of its order,
and the three free arguments of the assertion, in that order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (three rename)
open Force (Pf pad)
open Measure.Pinned (registered)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {E C D p r x t C' D' p' r' x' t' : Fin n}

private def args (p C D r x t : Fin n) : Fin 6 → Fin n :=
  Fin.cases p (Fin.cases C (Fin.cases D (three r x t)))

private theorem moveSlots (a : HF.Formula 3) (p C D r x t : Fin n) :
    rename (args p C D r x t) (atomic.translate a 0 1 2 Atomic.slots) =
      First.tr p C D (three r x t) a := by
  rw [Hierarchy.FirstHead.renameAtomic]
  have s : args p C D r x t ∘ Atomic.slots = three r x t := by
    funext i
    rfl
  rw [s]
  rfl

theorem transfer {P : HF.Formula 3} (sz : depth P ≤ 120)
    (law : Pf Γ (registered E (.move (atomic.translate P 0 1 2 Atomic.slots))) 0)
    (ep : Pf Γ (entry E p p') d) (ec : Pf Γ (entry E C C') d)
    (ed : Pf Γ (entry E D D') d) (er : Pf Γ (entry E r r') d)
    (ex : Pf Γ (entry E x x') d) (et : Pf Γ (entry E t t') d)
    (h : Pf Γ (First.tr p C D (three r x t) P) d) :
    Pf Γ (First.tr p' C' D' (three r' x' t') P) (d+200) := by
  rw [← moveSlots] at h ⊢
  have size : depth (atomic.translate P 0 1 2 Atomic.slots) ≤ 580 :=
    (Critical.forceDepth P _ _ _ _).trans (by omega)
  apply tuple size (by decide) law _ h
  exact Fin.cases ep (Fin.cases ec (Fin.cases ed
    (Fin.cases er (Fin.cases ex (Fin.cases et fun i => i.elim0)))))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
