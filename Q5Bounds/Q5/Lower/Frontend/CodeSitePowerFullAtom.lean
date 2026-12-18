import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportLayers
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportTyped
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonFire

/-! Read the actual fields of a singleton row. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Choice.SetForcing.Term (rowF consistentF)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit typedSize packageType)
open Greatest.Permutation (Row openRow)
namespace Insert
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}

theorem moveRow (E : EqEnv Γ) (sng : Pf Γ (doubleton z z s) 0)
    (row : Pf Γ (rowF z σ i y a) 0)
    (m : Pf Γ (.mem x s) 24) : Pf Γ (rowF x σ i y a) 6000 := by
  have eq := E.symm (Order.singletonOut (pad sng (by decide)) m)
  let g (z : Fin n) : Fin 5 → Fin n := Fin.cases z (Fin.cases σ (three i y a))
  have t : ∀ j, Pf Γ (.eq (g z j) (g x j)) 120 :=
    Fin.cases (pad eq (by decide)) (fun j => pad (E.refl _) (by decide))
  have sz : depth (rowF (0 : Fin 5) 1 2 3 4) ≤ 64 := of_decide_eq_true rfl
  have k := E.substitute _ (sz.trans (by decide)) (g z) (g x) t
  rw [renRow,renRow] at k
  exact pad (ap k row) (by omega)

theorem compareRow (E : EqEnv Γ) (sng : Pf Γ (doubleton z z s) 0)
    (row : Pf Γ (rowF z σ i y a) 0)
    (m : Pf Γ (.mem x s) 24) (r : Pf Γ (rowF x τ j u b) 24)
    (sz : depth Q ≤ 430)
    (go : ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
      Pf Ξ (.eq (g τ) (g σ)) 2048 → Pf Ξ (.eq (g j) (g i)) 2048 →
      Pf Ξ (.eq (g u) (g y)) 2048 → Pf Ξ (rename g Q) d) :
    Pf Γ Q (max d 6000 + 192) := by
  refine pad (openRow (Q:=Q) (e:=max d 6000+96) r (sz.trans (by decide)) ?_) (by omega)
  intro m' Δ f v _ _ src
  have w := moveRow E sng row m
  have wr : Pf Δ (rowF (f x) (f σ) (f i) (f y) (f a)) 6000 := carry v w
  refine pad (openRow (Q:=rename f Q) (e:=d) wr ((depth_rename f Q).le.trans (sz.trans (by decide))) ?_) (by omega)
  intro k' Ξ g l _ _ dst
  have t := Force.comp v l
  obtain ⟨et,ei,ey,_⟩ := (src.map l).compare dst (E.map t)
  rw [Line.rename_comp]
  exact go t et ei ey

end Insert

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
