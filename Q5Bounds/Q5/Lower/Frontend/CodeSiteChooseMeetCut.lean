import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject

/-! Open t|s at the actual lower test. Both the selector and its later
cut belong to the live comparison at τ by right-side inclusion. -/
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
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private guardRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
open private Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

theorem belowCut (k : Ground Γ) (co : Pf Γ (coordinateF τ) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF p s l) 0) :
    Pf Γ (stepF g τ t l) (2^120+86) := by
  have q : Hit Γ (cutF p s l) 0 := ⟨v,Order.Compose.small (dep_cut ..)⟩
  have inc : Pf Γ (Order.Compose.sub l p) 57 :=
    pad ((done q.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have rank := guardRank k (pad (ordOfReg (regularAt co)) (by decide))
    (pad (unpack u).right.left.pf (by decide)) inc
  exact Joint.shrink (pad u (by decide)) (pad inc (by decide)) rank

private theorem shaved (k : Ground Γ) (co : Pf Γ (coordinateF τ) 0)
    (u : Pf Γ (stepF g τ t p) (2^121)) (v : Pf Γ (cutF t s l) 0) :
    Pf Γ (stepF g τ t l) (2^122) := by
  let P := stepF g τ t t
  have a := belowCut (g:=g) (t:=t) (p:=t) (k.push P) (extra P co)
    (get List.mem_cons_self) (extra P v)
  exact pad (a.inlineProof (stepSelf u)) (by decide)

theorem withCutAt (c : Pf Γ (ex (cutF t.succ s.succ 0)) (2^220)) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l, Pf Δ (cutF (j t) (j s) l) 0 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^221) := by
  have h : Hit Γ (ex (cutF t.succ s.succ 0)) (2^220) :=
    ⟨c,by rw [depth_ex]; have r := dep_cut t.succ s.succ 0; omega⟩
  have a := use (added (cutF t.succ s.succ 0) Γ) 0 h.opened.pf
  exact pad (h.elim (e:=d) (done a) sz) (by omega)

theorem Active.withCut (a : Active Γ g B D η e τ t i x p y)
    (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (sm : Pf Γ (.mem s η) 566) (co : Pf Γ (coordinateF τ) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l, Pf Δ (.mem (j s) (j τ)) 0 → Pf Δ (.mem (j η) (j τ)) 0 →
      Pf Δ (cutF (j t) (j s) l) 0 → Pf Δ (stepF (j g) (j τ) (j t) l) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^222) := by
  let P := HF.Formula.mem s τ
  let R := HF.Formula.mem η τ
  let Δ := R :: P :: Γ
  have v := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) R)
  have st : Pf Δ P 0 := get (.tail _ List.mem_cons_self)
  have reg₀ := pad (regularAt co) (show 24 ≤ 512 by decide)
  have z := Pin.existsAt (k.map v) (extra R (extra P reg)) (extra R (extra P reg₀))
    (pad st (by decide)) t
  have h : Pf Δ Q (2^122+d+2^221) := by
    refine withCutAt z sz ?_
    intro m Ξ f j l cut
    let A := stepF (f g) (f τ) (f t) l
    have ext := Force.comp v j
    have jc := carry ext co
    rw [renCoord] at jc
    have r := shaved (k.map ext) jc (stepCarry ext a.below) cut
    have b := use (Force.comp ext (Joint.push Ξ A)) l (extra A (carry j st))
      (extra A (carry j (get (u:=R) List.mem_cons_self))) (extra A cut) (get List.mem_cons_self)
    exact b.inlineProof r
  exact pad ((h.inlineProof (extra P a.later)).inlineProof
    (Order.Compose.trans (ordinal reg₀) a.later sm)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
