import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonClosure

/-! The common lower bound works also at the full length. Each index has
a dense set of heads witnessing the corresponding decision. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

def DensePast (Γ : List (HF.Formula n)) (w W : Site n) (u σ y i z v : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h j, Pf Δ (.mem j (f i)) 48 → Pf Δ (Force.valid (w.map f) h) 512 →
      Pf Δ (edge (w.map f) h (f v)) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ a s, Pf Ξ (Force.valid (w.map (g ∘ f)) a) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) a (g h)) 512 → Pf Ξ (Force.valid (W.map (g ∘ f)) s) 512 →
      Pf Ξ (ready (W.map (g ∘ f)) (g (f u)) (g (f σ)) (g (f y)) (g j) s) 512 →
      Pf Ξ (covers (W.map (g ∘ f)) (g (f z)) a s) 512 → Pf Ξ .bot d) →
    Pf Δ .bot (max d moveBudget + 2^243)

def HistoryClosure (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    ∀ {e : Nat}, (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z,
        Lower Δ ⟨f C,f R,f (α 16)⟩ (targetSite (f ∘ α)) (f θ) (f v)
          (f a) (f s) (f t) (f B) z →
        DensePast Δ ⟨f C,f R,f (α 16)⟩ (targetSite (f ∘ α)) (f u) (f σ) (f y)
          (f i) z (f v) → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^244)

theorem HistoryClosure.short (k : HistoryClosure Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  exact k h names i a s v (.inl hi) ca vv vp hist ok
    (fun j z low _ => go j z low)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
