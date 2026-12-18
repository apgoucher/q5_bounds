import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep

/-! A firing of the first mix is witnessed by a selector below the
active refinement and an actual firing on its graph image. -/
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

structure Active (Γ : List (HF.Formula n)) (g B D η e τ t i x p y : Fin n) : Prop where
  selector : Pf Γ (.mem p B) 12500
  image : Pf Γ (.mem y D) 12500
  linked : Pf Γ (entry e p y) 12500
  later : Pf Γ (.mem η τ) 12500
  below : Pf Γ (stepF g τ t p) (2^121)
  firing : Pf Γ (fires g y τ t i x) (2^121)

theorem Active.map {j : Fin n → Fin m} (u : Active Γ g B D η e τ t i x p y)
    (v : Force.extend j Γ Δ) :
    Active Δ (j g) (j B) (j D) (j η) (j e) (j τ) (j t) (j i) (j x) (j p) (j y) :=
  ⟨carry v u.selector, carry v u.image, carry v u.linked, carry v u.later,
    stepCarry v u.below, carry v u.firing⟩

theorem Guard.active (z : Stage Γ g δ V) (lt : Pf Γ (.mem τ δ) 0)
    (r : Pf Γ (tripleF g τ t b) 24) (u : Guard Γ B D η e w p y τ i x a b 12500) :
    Active Γ g B D η e τ t i x p y := by
  let P := unionF a p b
  have j := Joint.push Γ P
  have k := (z.map j).splitGuard (extra P lt) (extra P r)
    (a:=a) (p:=p) (get List.mem_cons_self)
  have l : Pf Γ (stepF g τ t a) (12500+(2^120+86)) := k.1.inlineProof u.united
  have h := ((Joint.historyRow z.history lt t a).right.ap l).pf
  refine ⟨u.selector,u.image,u.linked,u.later,pad (k.2.inlineProof u.united) (by decide),?_⟩
  refine pad (d:=12500+(2^120+86)+1+24+12) ?_ (by decide)
  refine Goal.witness (P:=andF (hasF y.succ τ.succ i.succ x.succ 0)
      (tripleF g.succ τ.succ t.succ 0)) (d:=12500+(2^120+86)+1+24) a ?_
    (Order.Compose.small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done u.source).leftRight (done h)

variable {u : Fin n}

theorem First.openActive (z : First Γ f g X U V h u) (E : EqEnv Γ)
    (lt : Pf Γ (.mem τ (f 15)) 0)
    (hit : Pf Γ (fires g u τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ p y,
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) (j i) (j x) p y →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ j v w b hw row r
  have a := z.map v
  have sm : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine firstRow (E.map v) a.spec a.vacant hw row sm ?_
  intro m' Δ' j' v' p y a' k
  rw [Line.rename_comp]
  have l := Force.comp v v'
  exact use l p y (k.active ((z.map l).chain.middle) (carry l lt) (carry v' r))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
