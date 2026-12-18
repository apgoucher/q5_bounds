import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondHead

/-! # Earlier tests of a mix need only the old condition -/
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
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
variable {X h u q : Fin n}

variable {x' : Fin n}

theorem Second.bounds (z : Second Γ f g X U V h u q)
    (laws : Joint.Ordinals.Inputs Γ) (hq : Hit Γ (raw q) 72)
    (old : Pf Γ (stepF g (f 15) u u) 0) : Joint.Bounds Γ q u (f 15) := by
  have k := z.chain.middle.frame
  constructor
  · intro m Δ f j w t i x v lt mem row
    exact pad (Joint.earlyRow (k.map j) (hq.shiftRaw j)
      lt (j:=i) (y:=x) (b:=v) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i x v coord mem row
    have a := k.map j
    exact laws.reverse (pad (ordOfReg k.reg) (by decide)) j t (ordOfReg (regularAt coord))
      (Joint.rowStage a.ground (ordOfReg a.reg) (unpack (stepCarry j old)).left.pf mem row)

/-- Both firings come from the earlier cut. The trigger needed to compare
them uses inclusion only and is independent of the later validity test. -/
theorem Second.early (z : Second Γ f g X U V h u q)
    (b : Joint.Bounds Γ q u (f 15)) (old : Pf Γ (stepF g (f 15) u u) 0)
    (early : Pf Γ (.mem τ (f 15)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Pf Γ (fires g q τ t i x) 0) (r : Pf Γ (fires g q τ t i x') 0) :
    Pf Γ (.eq x x') (2^161) := by
  have a := z.chain.middle
  have hit := Joint.trigger a.ground a.history (unpack old).left.pf early co
    (unpack old).right.right.left (headSub z.last) test
  have c := evalAt old early co hit
  have move : Joint.Sends Γ g τ t q u Joint.H := b.back (g:=g) (r:=t) (c:=u) ⟨pad z.last (by decide),Order.Compose.small (dep_cut ..)⟩
    early (pad c (by decide))
  have k := ((Hit.mk c (Order.Compose.small (dep_con ..))).atSlot i).atSlot x
  exact pad (((k.left.ap (move.applyAt l)).atSlot x').ap (move.applyAt r)).pf (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

