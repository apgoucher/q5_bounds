import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionListing

/-! # Paying for arbitrary check witnesses in the shared context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open GraphKit (depth depth_rename)
open Force (Site Pf K)
open Hierarchy.FirstHead.CheckLow.Build (allChecks)
open GroundRules (Ready)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

variable {n : Nat} {Γ : List (HF.Formula n)} {Φ : List (HF.Formula 7)} {w : Site n}

def checked (Φ : List (HF.Formula 7)) := Order.closed 7 allChecks :: Φ

theorem useChecks {f : Fin 7 → Fin n}
    (j : Force.extend f (checked Φ) Γ) (h : Ready Γ rules)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) : Short.Rules Γ w :=
  ⟨A,O,E,pair,vacant h,unique h E, HeadForcing.Checks.map (Γ:=checked Φ) (.head _) j⟩

private theorem paidChecks (s : Shared Φ) : Shared (checked Φ) := by
  refine ⟨s.live,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks Hierarchy.FirstHead.CheckLow.Build.atSetup)
  exact s.facts p hp

theorem ofChecked (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^234) (stable : Stable Φ) (a : Listing (checked Φ)) : DC.Exclusion := by
  refine ofListing (paidChecks s) ?_ ?_
    (Stable.consClosed _ stable) a
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact capGap (by rw [Order.closed,depth_rename]; decide +kernel)
    exact cost p hp
  · rw [checked,List.length_cons]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
