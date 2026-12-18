import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseBuild
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTyped
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRank

/-! Any fresh row has a source with the very indices at which it is read.
Comparing ordered quadruples first keeps the selector, member and
original guard fixed in the substitution. -/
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

private def grant (η p y a τ i x b : Fin n) :=
  andF (.mem η τ) (andF (hasF y τ i x a) (unionF a p b))

private theorem renGrant (σ : Fin n → Fin m) (η p y a τ i x b : Fin n) :
    rename σ (grant η p y a τ i x b) = grant (σ η) (σ p) (σ y) (σ a) (σ τ) (σ i) (σ x) (σ b) := by
  simp only [grant,Line.rename_and,rename,renHas]
  rfl

private theorem grantSize (η p y a τ i x b : Fin n) :
    depth (grant η p y a τ i x b) ≤ 430 := of_decide_eq_true rfl

private theorem atGrant (E : EqEnv Γ) (L : Row Γ w τ' i' x' b' j k')
    (R : Row Γ w τ i x b l h) (u : Pf Γ (grant η p y a τ' i' x' b') 192) :
    Pf Γ (grant η p y a τ i x b) 12000 := by
  obtain ⟨et,ei,ex',eb⟩ := L.compare R E
  let tail : Fin 4 → Fin n := Fin.cases η (three p y a)
  let src : Fin 8 → Fin n := Fin.cases τ' (Fin.cases i' (Fin.cases x' (Fin.cases b' tail)))
  let dst : Fin 8 → Fin n := Fin.cases τ (Fin.cases i (Fin.cases x (Fin.cases b tail)))
  have h : ∀ j, Pf Γ (.eq (src j) (dst j)) 2048 :=
    Fin.cases et (Fin.cases ei (Fin.cases ex' (Fin.cases eb
      (fun j => pad (E.refl (tail j)) (by decide)))))
  have z := grantSize (4 : Fin 8) 5 6 7 0 1 2 3
  have r := E.substitute _ (z.trans (by decide)) src dst h
  rw [renGrant,renGrant] at r
  exact pad (ap r u) (by omega)

/-- Inspecting the mixed condition at a second quadruple still recovers
the source at the actual firing coordinate, index, value and guard. -/
theorem Guard.atTrigger (E : EqEnv Γ) (u : Guard Γ B D η e w p y τ' i' x' a b' 144)
    (R : Pf Γ (rowF w τ i x b) 24) : Guard Γ B D η e w p y τ i x a b 12500 := by
  have z : Pf Γ (grant η p y a τ i x b) 12192 := by
    refine openRow (Q:=grant η p y a τ i x b) (e:=12096) u.target
      ((grantSize ..).trans (by decide)) ?_
    intro m Δ f v j k L
    rw [renGrant]
    have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f b)) 24 := carry v R
    refine openRow (Q:=grant (f η) (f p) (f y) (f a) (f τ) (f i) (f x) (f b))
      (e:=12000) r ((grantSize ..).trans (by decide)) ?_
    intro m' Δ' g v' j' k' r'
    rw [renGrant]
    have t := Force.comp v v'
    have h := u.map t
    exact atGrant (E.map t) (L.map v') r'
      (((done h.later).leftRight ((done h.source).leftRight (done h.united))) (grantSize ..))
  have h := Hit.mk z (grantSize ..)
  unfold grant at h
  exact ⟨pad u.selector (by decide),pad u.image (by decide),pad u.linked (by decide),
    pad h.left.pf (by decide),pad h.right.left.pf (by decide),pad h.right.right.pf (by decide),
    pad R (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
