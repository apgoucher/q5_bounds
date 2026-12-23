import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEliminate

/-! # Ground inductions used in constructing the listing

The choice comparison uses two ordinal inductions. Three more handle
the coordinate agreement, coverage and least-move arguments. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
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

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

def auxiliary : List Rule :=
  registration :: coordinateRule :: Eliminate.registration :: comparisonRules

def payments : List (HF.Formula 7) :=
  auxiliary.map (fun r => Order.closed 7 r.sentence)

theorem funded : Shared payments := by
  refine ⟨liveSeven,?_⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput auxiliary z hz))

theorem priceBound (p : HF.Formula 7) (hp : p ∈ payments) : price p ≤ K := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  have h := z.safe
  rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
  unfold K
  omega

theorem paymentCount : payments.length = 5 := rfl

theorem resources (paid : Ready Γ auxiliary) :
    Ready Γ [registration] ∧ Ready Γ [coordinateRule] ∧
    Ready Γ [Eliminate.registration] ∧ Ready Γ comparisonRules := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.head _)
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.tail _ (.head _))
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact paid _ (.tail _ (.tail _ (.head _)))
  · exact paid.restrict (fun _ h => .tail _ (.tail _ (.tail _ h)))

theorem withPayments (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^233) (stable : Stable Φ) (supply : Listing (checked (payments ++ Φ))) :
    DC.Exclusion := by
  refine ofChecked (Shared.append funded s) ?_ ?_
    (by have z : Stable payments := Stable.closedMap auxiliary _; exact fun {_} f g e => Stable.append z stable f g e) supply
  · intro p h
    exact (List.mem_append.mp h).elim (priceBound p) (cost p)
  · rw [List.length_append,paymentCount]
    omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
