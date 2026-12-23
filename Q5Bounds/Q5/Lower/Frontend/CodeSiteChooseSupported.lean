import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollect
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain

/-! Transfer the raw condition across a mix with its previous cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

open GroundRules (Ready)
open private Five.currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {X h u q : Fin n}

private theorem rawFrom (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : SupportData Γ B D s η δ) (a : Ready Γ Collect.rules)
    (h : Pf Γ (spec M V H B D η (f 10)) 0) (old : Pf Γ (raw H) 360) :
    Hit Γ (raw M) (2^242) := by
  let P := raw H
  let r := Joint.push Γ P
  have c : Common Γ B D η (f 10) := common a k (Five.currentPair i) (functionAt i)
  have t := mixedRaw (k.map r) (extra P h)
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw ..)⟩ (c.map r)
  exact ⟨pad (t.inlineProof old) (by decide),Order.Compose.small (depthRaw ..)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
