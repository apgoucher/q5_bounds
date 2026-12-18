import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollect
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain

/-! # The raw and rank clauses for the two actual mixed sets -/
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

theorem First.support (z : First Γ f g X U V h u)
    (i : Force.extend f (context (setupTheory Ω)) Γ) (k : Joint.Ordinals.Inputs Γ)
    (r : Ready Γ Collect.rules) :
    Hit Γ (raw u) (2^242) ∧ Pf Γ (inLevelF u (f 15)) (2^243) := by
  have t := tables i
  have d : SupportData Γ (f 8) (f 2) (f 12) (f 13) (f 15) :=
    ⟨k,t.u.carrier,t.v.carrier,.inl (pad (Five.gaps (j:=graphMap f) (graphFacts i).1).1 (by decide))⟩
  have w := rawFrom i d r z.spec (emptyRaw z.vacant)
  have a := z.chain.middle
  exact ⟨w,pad (mixedRank k.ground a.regular a.layer z.spec w.pf) (by decide)⟩

theorem Second.support (z : Second Γ f g X U V h u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ) (k : Joint.Ordinals.Inputs Γ)
    (r : Ready Γ Collect.rules) :
    Hit Γ (raw q) (2^242) ∧ Pf Γ (inLevelF q (f 16)) (2^243) := by
  have t := tables i
  have d : SupportData Γ (f 4) (f 0) (f 14) (f 15) (f 16) :=
    ⟨k,t.a.carrier,t.b.carrier,.inl (pad (Five.gaps (j:=graphMap f) (graphFacts i).1).2 (by decide))⟩
  have old := PinBuild.rawOfMember t.v.carrier z.valid
  have w := rawFrom i d r z.next (pad old.pf (by decide))
  have a := z.chain.top
  exact ⟨w,pad (mixedRank k.ground a.regular a.layer z.next w.pf) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
