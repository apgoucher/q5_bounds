import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionLaw
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionCompress
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionEligible
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite

/-! # The bounded Union deduction for the selected generic rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

/-- Find a common stage first, then separate out the names with a two-step
path. Both edges of a path are tested at the same condition. -/
theorem produce (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω) : Produce Ω := by
  intro n Γ α e U W M h p x u vp xu low go
  refine pad (withStage (d:=2^249+2^247+160) e h low ?_) (by decide)
  intro m Δ f i θ J st
  have e₁ := comp e i
  have r := readyAt paid e₁
  refine withRows (Q:=.bot) (d:=2^249+2^247) r (targetSite (f ∘ α)) (f u) J
    (of_decide_eq_true rfl) ?_
  intro k Ξ g j z rows
  have ctx := comp e₁ j
  have h' := (h.map i).map j
  have st' := st.map j
  have small := (low.map i).map j
  have E := h'.data.low.ground.equality
  have zInside := st'.eligible ctx h' (rows.live E) rows.sub
  have down : Expand Ξ (targetSite (g ∘ f ∘ α)) (g (f u)) z := rows.expand E (preorderAt ctx)
  have up : Compress Ξ (targetSite (g ∘ f ∘ α)) (g (f u)) z := Rows.compress rows st' h' small
  have a := carryValid (comp i j) vp
  have b := carryEq (comp i j) xu
  have result := law ctx h' up down small a b
  exact go (comp i j) z zInside result

theorem bounded (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω) :
    Short Ω (closedAt (PureZFCore.sentence .union)) := unionOf (produce paid)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
