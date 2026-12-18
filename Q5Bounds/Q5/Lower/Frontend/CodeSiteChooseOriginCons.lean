import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginJoint

/-! Consistency for the first mix follows from a common-image test
at each pair of active selectors. -/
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
variable {u : Fin n}

theorem Meeting.map {j : Fin n → Fin m} (l : Meeting Γ f g u τ t)
    (v : Force.extend j Γ Δ) : Meeting Δ (j ∘ f) (j g) (j u) (j τ) (j t) :=
  fun k => l (Force.comp v k)

theorem First.consistent (z : First Γ f g X U V h u)
    (lt : Pf Γ (.mem τ (f 15)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (h₀ : Pf Γ (Order.Compose.test g u τ t) 0) (meet : Meeting Γ f g u τ t) :
    Pf Γ (consistentF g u u τ t) (2^248) := by
  let P := fires g.succ.succ u.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ u.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have v := Force.comp (up Γ) (up _)
  have k := Force.comp (Force.comp v (Joint.push Θ P)) (added R (P :: Θ))
  have c := carry k coord
  have a := carry k h₀
  rw [renCoord] at c
  rw [renTest] at a
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := (z.map k).same (carry k lt) c a (meet.map k)
    (i:=2) (x:=1) (x':=0) (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g u u τ t))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
