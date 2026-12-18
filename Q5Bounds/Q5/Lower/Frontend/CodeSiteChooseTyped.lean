import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTypedParts
import Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped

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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open Greatest.Permutation (Row openRow)
open private Order.Compose.readType from Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped

variable {τ' i' x' a' : Fin n}

private theorem otherParts (E : EqEnv Γ) (h : Hit Γ (typed w τ' i' x' a') 0)
    (row : Pf Γ (rowF w τ i x a) 24) : Pf Γ (typedParts τ i x a) 12192 := by
  refine openRow (Q:=typedParts τ i x a) (e:=12096) h.left.pf
    ((partsSize ..).trans (by decide)) ?_
  intro m Δ f u j k l
  rw [renParts]
  have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f a)) 24 := carry u row
  refine openRow (Q:=typedParts (f τ) (f i) (f x) (f a)) (e:=12000) r
    ((partsSize ..).trans (by decide)) ?_
  intro m' Δ' g v j' k' r'
  rw [renParts]
  have i := Force.comp u v
  have p : Pf Γ (typedParts τ' i' x' a') 24 := h.right.pf
  have z := carry i p
  rw [renParts] at z
  exact atParts (E.map i) (l.map v) r' z

theorem typeAtRow (E : EqEnv Γ) (h : Hit Γ (raw y) 72)
    (m : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24) :
    Hit Γ (typed w τ i x a) 20000 := by
  refine ⟨pad (Order.Compose.readType (d:=15000) (h.typeAt m) (typedSize ..) ?_)
    (by decide),typedSize ..⟩
  intro m Δ f u τ' i' x' a' c
  have r : Pf Δ (rowF (f w) (f τ) (f i) (f x) (f a)) 24 := carry u row
  have p := otherParts (E.map u) c r
  change Pf Δ (rename f (andF (rowF w τ i x a) (typedParts τ i x a))) _
  rw [Line.rename_and,renRow,renParts]
  exact pad ((done r).leftRight (done p) (typedSize ..)) (by decide)

theorem typeAtHas (E : EqEnv Γ) (h : Hit Γ (raw y) 72)
    (k : Pf Γ (hasF y τ i x a) 0) : Hit Γ (typedParts τ i x a) 21000 := by
  let P := andF (.mem 0 y.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  have u := added P Γ
  have t : Hit Γ (ex P) 0 := ⟨k,of_decide_eq_true rfl⟩
  have r := typeAtRow (w:=0) (E.map u) (h.shiftRaw u) t.opened.left.pf t.opened.right.pf
  refine ⟨pad (t.elim (p:=typedParts τ i x a) (e:=20024) ?_ (partsSize ..))
    (by decide),partsSize ..⟩
  rw [renParts]
  exact done r.right.pf

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
