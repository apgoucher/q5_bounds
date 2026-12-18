import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonShell

/-! # From the interpreted numerical guard to the ambient numbers

The universal definition of a number in the rank is tested at the one
inductive set supplied by the rank's region law. Membership in that set
has the ambient number predicate as its defining property.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.first
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  from Q5Bounds.Q5.Lower.RejectRoot

theorem guardCode : guard = Tag.code (number (0 : Fin 1)) := by
  unfold guard Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  rw [Tag.tupleCode]
  · change Tag.code (rename (fun _ => (0 : Fin 1)) (number (0 : Fin 1))) = _
    rw [Line.rename_number]
  · intro i
    exact Fin.cases ⟨.here,rfl,rfl⟩ (fun j => j.elim0) i

theorem guardDepth (U w : Fin n) :
    depth (rel (number (0 : Fin 1)) U (fun _ => w)) ≤ 1024 := by
  rw [Tag.depthRel _ _ _ (0 : Fin 1) (fun _ => 0)]
  decide +kernel

theorem guardLiteral : Tag.literal (Tag.code (number (0 : Fin 1))) = true := by
  decide +kernel

theorem omegaExists (G : Ground Γ U) :
    Pf Γ (ex (andF (.mem 0 U.succ) (andF (LaverWA0.VonNeumannArithmetic.inductiveSet 0)
      (entryDomain 0)))) 192 := by
  have h := G.site.region
  have sz : depth (rename (fun _ => U) Line.regionF) ≤ 950 := by
    rw [depth_rename];decide +kernel
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at h sz
  have r := h.right (fit (by omega))
  rw [depth_and] at sz
  have t := r.right (fit (by omega))
  rw [depth_and] at sz
  have m := t.right (fit (by omega))
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at m
  exact m

theorem omegaUse (G : Ground Γ U) {ω : Fin n}
    (insideInd : Pf Γ ((inductIn U ω).imp (.mem w ω)) 26)
    (ind : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet ω) 24)
    (dom : Pf Γ (entryDomain ω) 24) : Pf Γ (number w) 1100 := by
  have t := insideOmega G ind dom
  have f : Pf Γ (Superhuge.both (.mem w ω) (number w)) 26 :=
    (dom.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (f.left (of_decide_eq_true rfl)) (ap insideInd t)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
