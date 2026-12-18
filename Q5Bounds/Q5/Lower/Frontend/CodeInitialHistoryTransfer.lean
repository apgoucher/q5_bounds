import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldBase

/-! # Transfer to the name with the old activation tags

The inclusion and proper-history deductions may require different
collections of graph clauses. Each receives its own clauses with the
same interpretation of the seven original names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {Ψ : List (HF.Formula 7)} {α : Fin 7 → Fin n}
  {x r C T C' B' r' x' : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Inclusion (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α Φ Γ →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Pf Γ (contains ⟨C',B',q⟩ q Y x') (2^247)

def Moves (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α Φ Γ →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Replies Γ ⟨C',B',q⟩ q η Y r'

def allocation (Φ Ψ : List (HF.Formula 7)) :=
  GroundRules.extendBy [Old.test.rule] (Φ ++ Ψ)

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

theorem allocationPaid (s : Shared Φ) (t : Shared Ψ) : Shared (allocation Φ Ψ) := by
  refine Shared.append ⟨liveSeven,?_⟩ (Shared.append s t)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput [Old.test.rule] z hz))

theorem allocationCost (a : ∀ p ∈ Φ, price p ≤ K) (b : ∀ p ∈ Ψ, price p ≤ K) :
    ∀ p ∈ allocation Φ Ψ, price p ≤ K := by
  intro p hp
  rcases List.mem_append.mp hp with v | v
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
    have h := z.safe
    rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
    unfold K
    omega
  · exact (List.mem_append.mp v).elim (a p) (b p)

theorem allocationLength (u : Φ.length ≤ 2^231) (v : Ψ.length ≤ 2^230) :
    (allocation Φ Ψ).length ≤ 2^232 := by
  rw [allocation,GroundRules.extendBy,List.length_append,List.length_map,
    List.length_singleton,List.length_append]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
