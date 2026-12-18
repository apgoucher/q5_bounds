import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewSingle
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewAvail

/-! # Three elementary inputs at the allowance of the order tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient levelFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open GraphKit (singleFormula)
open VonNeumannArithmetic (doubleton)
open Force (Pf get ap)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Order.Compose (Goal done)
open private levelLaws levelInputs levelEnv from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique
open private singleLaw from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewSingle

theorem DC.levelTotalLow : D scope (ambient (Hierarchy.Compute.total .level) Fin.elim0) (2^253+2^240) :=
  Stored.grow (DC.atRanks (Hierarchy.Compute.atSetup .level))

theorem DC.levelUniqueLow : D scope (ambient (univalent levelFormula) Fin.elim0) (2^253+2^240) := by
  have h := Order.Compose.Lambda.unique Order.Compose.Lambda.inclusion levelEnv (.tail _ (.head _)) (.head _)
  have v := h.transport le_rfl levelInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

theorem DC.singleUniqueLow : D scope (ambient (univalent singleFormula) Fin.elim0) (2^253+2^240) := by
  have h := singleLaw (Γ:=levelLaws) (.tail _ (.head _))
  have v := h.transport le_rfl levelInputs
  rw [Line.read_ambient, show nm ∘ (Fin.elim0 : Fin 0 → Idx frame) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
