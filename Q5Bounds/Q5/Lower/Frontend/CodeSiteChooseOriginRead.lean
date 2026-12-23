import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOrigin

/-! Open a firing to recover its row and guard. -/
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

/-- Open a firing to its row and actual active guard. -/
theorem openFiring (h : Pf Γ (fires g M τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ w b, Pf Δ (.mem w (j M)) 24 → Pf Δ (rowF w (j τ) (j i) (j x) b) 24 →
      Pf Δ (tripleF (j g) (j τ) (j t) b) 24 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+144) := by
  let P := andF (hasF M.succ τ.succ i.succ x.succ 0) (tripleF g.succ τ.succ t.succ 0)
  let R := andF (.mem 0 M.succ.succ) (rowF 0 τ.succ.succ i.succ.succ x.succ.succ 1)
  have u : Hit Γ (ex P) 0 := ⟨h,Order.Compose.small (dep_fire ..)⟩
  have v : Hit (P :: Γ.map (rename Fin.succ)) (ex R) 24 := u.opened.left
  have a := added P Γ
  have r := added R (P :: Γ.map (rename Fin.succ))
  have z := use (Force.comp a r) 0 1 v.opened.left.pf v.opened.right.pf (carry r u.opened.right.pf)
  apply pad (d:=max 0 (max 24 d + 48)+48) _ (by omega)
  refine u.elim (e:=max 24 d+48) ?_ sz
  refine v.elim (e:=d) ?_
  rw [Line.rename_comp]
  exact done z

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
