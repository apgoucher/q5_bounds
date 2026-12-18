import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
import Q5Bounds.Q5.Lower.Frontend.CodeJointLow

/-! # The fixed regular stage for a union name

Choose the stage containing the original name before the forcing condition
is given. Projections of all later conditions use this same stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}
variable {θ J : Fin n}

structure Stage (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (x θ J : Fin n) : Prop where
  low : CheckRank.Frame Γ θ J
  small : Pf Γ (.mem θ (α 6)) 24
  below : Pf Γ (.mem θ (α 11)) 24
  inside : Pf Γ (.mem x J) 512
  live : Pf Γ (named (targetSite α) x) 512
  order : Order.Frame Γ (α 11) (α 14) (α 15)
  pair : Order.pairLaw n ∈ Γ
  law : Order.closed n LowTag.law ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512

theorem Stage.map (h : Stage Γ α x θ J) (i : Force.extend f Γ Δ) :
    Stage Δ (f ∘ α) (f x) (f θ) (f J) :=
  ⟨h.low.map i,carry i h.small,carry i h.below,carry i h.inside,carry i h.live,
   h.order.map i,Graph.carryPair i h.pair,DecoderArithmetic.Values.closedMap i h.law,
   carry i h.zero⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
