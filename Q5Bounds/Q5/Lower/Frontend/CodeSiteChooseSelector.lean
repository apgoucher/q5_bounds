import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

/-! # Projection to the selector order

The selector already belongs to the lower level, so its own restriction
is itself. Restrict the comparison to that level and then package the
corresponding initial segment of the given history.
-/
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}

open GraphKit.Orders (relationF)
open PinBuild
open private Five.inRank Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

theorem projectStep (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (st : Pf Γ (.mem s τ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t s j) 0) :
    Pf Γ (stepF g s j p) (2^157+2^101+123) := by
  let P := cutF p s p
  have low := Five.fixedLow k (ordinal reg) (pad (Five.inRank src p0) (by decide))
  have a := orderedStep (g:=g) (t:=s) (s:=τ) (x:=t) (y:=p) (a:=j) (b:=p)
    (k.push P) (extra P reg) (pad (extra P (regularAt co)) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof low) (by decide)

theorem projectSelector (k : Ground Γ) (reg : Pf Γ (regularF s) 512)
    (big : Pf Γ (regularF δ) 512) (hist : Pf Γ (Order.history g δ) 0)
    (st : Pf Γ (.mem s τ) 0) (td : Pf Γ (.mem τ δ) 0)
    (co : Pf Γ (coordinateF τ) 0) (src : Pf Γ (Pin.carrier B s) 48)
    (p0 : Pf Γ (.mem p B) 0) (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t s j) 0) :
    Pf Γ (relationF s j p) (2^158) := by
  let P := HF.Formula.mem s δ
  have a := projectStep k reg st co src p0 u v
  have r := historyCut (t:=s) (extra P big) (get List.mem_cons_self)
    (pad (extra P hist) (by decide))
  have z := r.inlineProof (Order.Compose.trans (ordinal big) td st)
  exact pad (Order.introduce (z.andI a (Order.recordFits g s j p))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
