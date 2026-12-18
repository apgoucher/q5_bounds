import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankValue
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique

/-! # All ranks are ordinals in the seven-slot graph scope

Reuse the proof of uniqueness before its final height padding. The
two induction instances are supplied in parallel. -/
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

open Order.Compose.Rho
open private rankLaws rankEnv rankInputs from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique

private def valueLaws : List (HF.Formula 0) :=
  Order.closed 0 (inductionF (Order.Compose.Rho.value 0)) :: rankLaws

private theorem valueInputs : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame)
    valueLaws (2^253+4650) := by
  refine ⟨rankInputs.live, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient]
    have d := Hierarchy.inductionGround (Order.Compose.Rho.value 0)
      ((valueSize (0 : Fin 1)).trans (by decide))
    rw [show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
    exact DC.atRanks (d.enlarge (by decide) le_rfl)
  exact rankInputs.facts p h

private theorem values : Force.Pf valueLaws (.all (Order.Compose.Rho.value 0)) 3000 := by
  have u := Order.Compose.Rho.unique inclusion rankEnv (.tail _ (.head _)) (.head _)
  change Force.Pf rankLaws (rename Fin.elim0 (.all (holds 0))) 1500 at u
  rw [rename,renHolds] at u
  let p := HF.Formula.all (holds (0 : Fin 1))
  have E : Order.EqEnv (p::valueLaws) := (rankEnv.push _).push _
  have t := ordinalValues E (Force.get List.mem_cons_self) (.tail _ (.head _))
  exact t.inlineProof (Order.extra _ u)

/-- A law available at both rank rows, before either order axiom is used. -/
theorem rankOrdinal : D scope (ambient (.all (Order.Compose.Rho.value 0)) Fin.elim0) (2^253+7650) := by
  have v := values.transport le_rfl valueInputs
  rw [Line.read_ambient, show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) = Fin.elim0
    from funext fun i => i.elim0] at v
  exact v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
