import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectCore
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBounds

/-! # Collecting support bounds over the selectors of an actual mix

Whenever the contribution is nonvacuous, every selector belongs to
V_s with s strictly below the stage. The same two applications of the
generic collection rule serve each of the four mixes.
-/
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
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open GroundRules (Ready)

private theorem withCollectTop (r : Ready Γ Collect.rules) (k : SupportData Γ B D s η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional e) 168)
    {index : Bool} (test : Pf Γ (stageTest index θ) 0) (init : Pf Γ (.mem α θ) 24)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (sz : depth Q ≤ 430) (body : Collect.Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^232) := by
  refine CollectBounds.collect (R:=Collect.predicate index) (σ:=two e θ)
    (by decide) (Collect.size index) (Collect.useRules r index) k.laws
    k.laws.ground.equality pair top lt init sz ?_
  intro m Δ f u β high before cv
  rw [SetArithmetic.two_map] at cv
  have stage := top.map u
  exact body u β high before
    (Collect.covered (k.map u) (e:=f e) (carry u fn)
      (Collect.carryStage u test) (stage.below high) cv)

theorem common (r : Ready Γ Collect.rules) (k : SupportData Γ B D s η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional e) 168) : Common Γ B D η e := by
  apply Collect.toCommon k
  intro m Δ j u index θ α V test init late levelAt Q d sz body
  let P := HF.Formula.mem (j s) θ
  let t := Joint.push Δ P
  let i := Force.comp u t
  let K := k.map i
  have reg := Collect.regularOf test
  have top : CheckRank.Frame (P :: Δ) θ V :=
    ⟨K.laws.ground,extra P reg,pad (extra P levelAt) (by decide)⟩
  have lt := (k.map u).below (ordOfReg reg) late
  have out := withCollectTop (r.map i) K (i _ pair) (e:=j e) (carry i fn)
    (extra P test) (extra P init) top (get List.mem_cons_self) sz (body.push P)
  exact pad (out.inlineProof lt) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
