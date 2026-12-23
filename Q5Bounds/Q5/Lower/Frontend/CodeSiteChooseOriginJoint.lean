import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginActive

/-! Compare two active images at a single lower test. Once a common
image passes that test, both refinement clauses can be read there.
Constructing a union with the test condition is unnecessary. -/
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
variable {u y' p' : Fin n}

structure MeetTest (Γ : List (HF.Formula n)) (g δ τ t y y' z : Fin n) : Prop where
  left : Pf Γ (stepF g δ z y) (2^245)
  right : Pf Γ (stepF g δ z y') (2^245)
  test : Pf Γ (Order.Compose.test g z τ t) (2^245)

theorem MeetTest.same (m : MeetTest Γ g δ τ t y y' z)
    (lt : Pf Γ (.mem τ δ) 0) (coord : Pf Γ (coordinateF τ) 0)
    (l : Active Γ g B D η e τ t i x p y)
    (r : Active Γ g B D η e τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140) := by
  have a := evalAt m.left lt coord m.test
  have b := evalAt m.right lt coord m.test
  have u := Joint.retain a l.firing
  have v := Joint.retain b r.firing
  have w := ((Hit.mk a (Order.Compose.small (dep_con ..))).atSlot i).atSlot x
  exact pad (((w.left.ap u).atSlot x').ap v).pf (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
