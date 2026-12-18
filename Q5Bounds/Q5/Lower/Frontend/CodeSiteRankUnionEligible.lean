import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStage

/-! # Returning the filtered name to the universe

All accepted rows lie in the one regular stage selected for their
parent. A subset of that stage belongs to the listed rank, hence
also to the high rank. The latter bound discharges the rank input
of the hereditary-row certificate.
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

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

theorem Stage.eligible (s : Stage Γ α x θ J)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (b : Live.Rows Γ (targetSite α) z)
    (r : Pf Γ (Order.Compose.sub z J) 512) :
    Inside Γ (targetSite α) (α 12) z (2^243) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have lo := CheckRank.subsetIn s.low u.data.low s.small r
  have hi := CheckRank.memberIn u.data.low u.data.high u.data.rise lo
  have t := Live.ofRows u.data s.pair k.unions b (pad hi (by decide))
  exact ⟨pad lo (by decide),pad t (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
