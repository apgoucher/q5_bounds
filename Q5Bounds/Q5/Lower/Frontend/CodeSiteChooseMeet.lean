import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetLink

/-! Both mixes can use the same proof that an active pair admits
a common selector and a common upper image. -/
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

set_option maxHeartbeats 200000 in
theorem withMeet (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (K : Stage Γ g δ V) (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (reg : Pf Γ (regularF s) 512) (small : Pf Γ (.mem s η) 566)
    (sd : Pf Γ (entry (f 10) s δ) 512) (lt : Pf Γ (.mem τ δ) 0)
    (co : Pf Γ (coordinateF τ) 0)
    (a : Active Γ g B D η (f 10) τ t h x p y)
    (b : Active Γ g B D η (f 10) τ t h x' p' y')
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ l z, Winning Δ (j g) (j B) (j D) (j (f 10)) (j s) (j δ) (j η) (j τ) (j t)
        (j y) (j y') l z → Pf Δ (rename j Q) d) : Pf Γ Q (d+2^232) := by
  apply pad (d:=2^231+267+d+2^161+2^222) _ (by omega)
  refine a.withCut K.ground reg small co sz ?_
  intro m Δ j v l st later cut below
  have c := carry v co
  have r := carry v reg
  rw [renCoord] at c
  rw [renReg] at r
  have l₀ := (a.map v).project (K.map v) r st (carry v lt) c (moveTable v src) cut
  have l₁ := (b.map v).project (K.map v) r st (carry v lt) c (moveTable v src) cut
  have sz' : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine withLinked (Force.comp ext v) (moveTable v src) (moveTable v dst)
    (carry v sd) l₀ sz' ?_
  intro m' Ξ j' v' z lB ez
  rw [Line.rename_comp]
  have w := Force.comp v v'
  have L := carry v' l₀
  have R := carry v' l₁
  rw [renameRelation] at L R
  have left := (a.map w).transport (Force.comp ext w) (K.map w) (moveTable w src)
    (moveTable w dst) (carry w sd) ez L
  have right := (b.map w).transport (Force.comp ext w) (K.map w) (moveTable w src)
    (moveTable w dst) (carry w sd) ez R
  have zD := imageMember (K.map w) (moveTable w dst) left
  let P := HF.Formula.mem z ((j' ∘ j) D)
  have c := carry v' cut
  rw [renCut] at c
  have b₀ := use (Force.comp w (Joint.push Ξ P)) (j' l) z
    ⟨extra P lB,get List.mem_cons_self,extra P ez,extra P (carry v' later),
      extra P c,extra P (stepCarry v' below),pad (extra P left) (by decide),
      pad (extra P right) (by decide)⟩
  exact b₀.inlineProof zD

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
