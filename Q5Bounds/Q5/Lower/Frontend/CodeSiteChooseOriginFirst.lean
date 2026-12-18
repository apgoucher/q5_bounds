import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginCons
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupported

/-! The validity test for the first mix reduces to comparing the images
of two selectors at a common test. Rank, support, the empty head and
all row and guard decompositions are proved internally. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {u : Fin n}

open private Five.registeredClosed from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour

def MeetsFirst (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u, First Γ f g X U V h u → ∀ τ t,
      Pf Γ (.mem τ (f 15)) 0 → Pf Γ (coordinateF τ) 0 → Meeting Γ f g u τ t

theorem firstValidOfMeeting (paid : ∀ r ∈ Collect.rules, closedAtInput r.sentence ∈ Ω)
    (meet : MeetsFirst Ω) : FirstValid Ω := by
  intro n Γ f i l a g X U V h u z
  have c : Ready Γ Collect.rules := fun r hr =>
    Five.registeredClosed i (setupKept (paid r hr))
  obtain ⟨r,rank⟩ := z.support i l c
  apply pad (d:=2^248+86) _ (by decide)
  refine Order.Compose.build (d:=2^248) (pad rank (by decide))
    (pad rank (by decide)) (pad r.pf (by decide)) ?_
  intro m Δ j v τ t lt coord test
  have h : Meeting Δ (j ∘ f) (j g) (j u) τ t := meet (Force.comp i v) (l.map v) (a.map v) (c.map v) _ _ _ _ _ _
    (z.map v) τ t lt coord
  exact (z.map v).consistent lt coord test h

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
