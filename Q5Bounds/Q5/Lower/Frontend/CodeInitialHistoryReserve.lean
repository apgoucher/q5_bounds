import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryListing
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLevel
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFire
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRoster
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraph

/-! # Reserving the graph name

One separation instance allocates the listing. The extra payment
covers equality of checked values. Two inductions supply
a bound on the old name and an ordinal coordinate above that bound. -/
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

  {E : Fin n} {d : Nat}

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

def charges (extra : Rule) : List Rule := extra :: test.rule :: Coverage.regionRules

def provision (extra : Rule) (Φ : List (HF.Formula 7)) := GroundRules.extendBy (charges extra) Φ

variable {extra : Rule}

theorem supplies {g : Fin 7 → Fin n} (i : Force.extend g (provision extra Φ) Γ) :
    Force.extend g Φ Γ ∧ Ready Γ Coverage.regionRules ∧ Ready Γ [test.rule] ∧ Ready Γ [extra] := by
  have h := (GroundRules.ready (charges extra) Φ).map i
  refine ⟨fun _ v => i _ (List.mem_append_right _ v),h.restrict (fun _ v => .tail _ (.tail _ v)),?_,?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h _ (.tail _ (.head _))
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h _ (.head _)

private theorem settled (s : Shared Φ) : Shared (provision extra Φ) := by
  refine Shared.append ⟨liveSeven,?_⟩ s
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (GroundRules.atInput (charges extra) z hz))

theorem provided (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^232) (stable : Stable Φ) (a : Coverage.Enumeration (provision extra Φ)) :
    DC.Exclusion := by
  refine Coverage.ofEnumeration (settled (extra:=extra) s) ?_ ?_
    (Stable.append (Stable.closedMap (charges extra) _) stable) a
  · intro p hp
    rcases List.mem_append.mp hp with v | v
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
      have h := z.safe
      rw [price,Order.closed,depth_rename,GroundRules.Rule.sentence,depthClose]
      unfold K
      omega
    · exact cost p v
  · rw [provision,GroundRules.extendBy,List.length_append,List.length_map,
      show (charges extra).length = 4 by rfl]
    omega

theorem reserve (C : Short.Rules Γ w) (h : Ready Γ PathName.rules)
    (paid : Ready Γ [test.rule]) (σ Y E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S F, Pf Δ (checkAt S (f σ)) 0 →
      Table Δ (w.map f) S (f σ) (f Y) (f E) F → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d + 1248) := by
  refine pad (HeadForcing.withCheck (d:=max 626 d+1200) (Q:=.bot) C.checks σ
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f k S ck
  refine withTable (C.map k) (h.map k) (paid.map k) S (f σ) (f Y) (f E) ?_
  intro l Ξ g j F t
  exact go (comp k j) (g S) F (Decide.carryCheck j ck) t

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
