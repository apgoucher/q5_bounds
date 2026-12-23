import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryConstruct
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFinal
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPushTests

/-! # Exclusion from the two transfers -/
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

  {Ψ : List (HF.Formula 7)}

theorem ofTransfers (u : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^231) (inc : Inclusion Φ)
    (v : Shared Ψ) (price' : ∀ p ∈ Ψ, price p ≤ K)
    (len' : Ψ.length ≤ 2^230) (a : Stable Φ) (b : Stable Ψ) (moves : Moves Ψ) : DC.Exclusion :=
  ofImage (allocationPaid u v) (allocationCost cost price') (allocationLength len len')
    (Stable.append (Stable.closedMap [Old.test.rule] _) (a.append b)) (construct inc moves)

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

def Mixed (rs : List Rule) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}, Force.extend α transportTests Γ →
    Ready Γ rs →
    ∀ {p t η r x C B T C' B' r' x' q Y}, Scope Γ α p t η r x C B T C' B' r' x' q →
      Old.Name Γ ⟨C,B,q⟩ x (α 0) Y → Replies Γ ⟨C',B',q⟩ q η Y r'

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem transportStable : Stable transportTests := by
  have a : Stable licences := by
    intro m f g h
    simp only [licences,testAt,List.map_cons,List.map_nil,Measure.Pinned.registered,Line.rename_comp,
      Function.comp_def,h]
  have b : Stable fixedTheory := Stable.closedMap Hierarchy.FirstHead.CheckLow.rules _
  exact fun {_} f g e => Stable.append a b f g e

theorem ofMixed {rs : List Rule} (len : rs.length ≤ 2^229)
    (inc : Inclusion transportTests) (m : Mixed rs) : DC.Exclusion := by
  refine ofTransfers (Ψ:=GroundRules.extendBy rs transportTests) transportPaid transportCost
    (transportLength.trans (by decide)) inc ?_ ?_ ?_ transportStable
      (Stable.append (Stable.closedMap rs _) transportStable) ?_
  · refine Shared.append ⟨liveSeven,?_⟩ transportPaid
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (GroundRules.atInput rs z hz))
  · intro p hp
    rcases List.mem_append.mp hp with v | v
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
      have h := z.safe
      rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
      unfold K
      omega
    · exact transportCost p v
  · rw [GroundRules.extendBy,List.length_append,List.length_map]
    have := transportLength
    omega
  · intro n Γ α j
    have i : Force.extend α transportTests Γ := fun _ h => j _ (List.mem_append_right _ h)
    intro p t η r x C B T C' B' r' x' q Y scope name
    exact m i ((GroundRules.ready rs transportTests).map j) scope name

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
