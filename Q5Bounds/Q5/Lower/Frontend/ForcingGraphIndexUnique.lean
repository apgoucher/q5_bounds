import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankUnique
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTight

/-! # Rank uniqueness in the raw witness scope

Transport a closed rank calculation with no free representatives. Its
four equality rules hold in the current scope. The two additional
hypotheses come from ground proofs carried through the seven binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient rankFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

private def rankLaws : List (HF.Formula 0) :=
  Order.closed 0 (inductionF Order.Compose.Rho.Q) ::
  Order.closed 0 (PureZFCore.sentence .extensionality) :: Stored.theory 0

private theorem rankEnv : Order.EqEnv rankLaws :=
  ((Stored.env 0).push _).push _

private theorem rankInputs : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
    rankLaws (2^253+4650) := by
  have a : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
      (Stored.theory 0) (2^253+4650) :=
    Stored.init eqLaws (by decide) _ (fun i => i.elim0)
  refine ⟨a.live, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient]
    have d := Hierarchy.inductionGround Order.Compose.Rho.Q
      ((Order.Compose.Rho.holdDepth (0 : Fin 1)).trans (by decide))
    rw [show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact DC.atRanks (d.enlarge (by decide) le_rfl)
  rcases List.mem_cons.mp h with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (DC.atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  exact a.facts p h

private theorem tightFrom
    (h : Force.Pf rankLaws (rename Fin.elim0 (univalent rankFormula)) 1500) :
    Tight := by
  have v := h.transport le_rfl rankInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

theorem tightOf (inc : Order.Compose.Rho.Inclusion) : Tight :=
  tightFrom (Order.Compose.Rho.unique inc rankEnv (.tail _ (.head _)) (.head _))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
