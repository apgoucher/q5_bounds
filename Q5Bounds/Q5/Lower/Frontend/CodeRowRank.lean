import Q5Bounds.Q5.Lower.Frontend.CodeRowRankPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowRankSteps

/-! # The rank of a raw row at a larger coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

private theorem atLayers (d₁ : Layer Γ s) (d₂ : Layer Γ u) (d₃ : Layer Γ v)
    (d₄ : Layer Γ b) (top : Layer Γ t)
    (i : Pf Γ (.mem c s) 24) (i₁ : Pf Γ (.mem s u) 24)
    (i₂ : Pf Γ (.mem u v) 24) (i₃ : Pf Γ (.mem v b) 24) (i₄ : Pf Γ (.mem b t) 24)
    (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (r : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  let P := andF (ordered c.succ.succ j.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))
  have hit : Hit Γ (ex (ex P)) 0 := h
  have f := Force.comp (added (ex P) Γ) (added P _)
  have h' := hit.opened.opened
  have c₁ := carryIn f (d₁.contains i)
  have j₁ := carryIn f (d₁.contains (trans d₁.ordinal i l))
  have y₁ := carryIn f (mono d₁.ground d₁.ordinal d₁.existsLevel i m)
  have a₁ := carryIn f (mono d₁.ground d₁.ordinal d₁.existsLevel i r)
  have left := pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (Force.carry f i₁) (Force.carry f i₂) (h'.left.pad (by decide))
    (pad (e:=2^100+1024) c₁ (by decide)) (pad j₁ (by decide))
  have right := pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (Force.carry f i₁) (Force.carry f i₂) h'.right.left y₁ a₁
  have out := pairRank (d₃.map f) (d₄.map f) (top.map f)
    (Force.carry f i₃) (Force.carry f i₄) h'.right.right left right
  apply pad (d:=max 0 (2^118)+48) _ (by decide)
  refine hit.elim (e:=2^118) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (2^116)+48) _ (by decide)
  refine hit.opened.elim (e:=2^116) ?_
  rw [renIn]
  exact (done out).raise (by decide)

theorem finish (h : Top Γ t) (steps : Steps Γ c b 4) (i : Pf Γ (.mem b t) 24)
    (r : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (k : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  cases steps with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact atLayers d₁ d₂ d₃ d₄ h.here first i₁ i₂ i₃ i r l m k

end Rank

/-- A row from any earlier coordinate is small at t. The level witness
at t is supplied by `levelExists` applied to the original raw bound. -/
theorem rowRank (k : Ground Γ) (ct : Pf Γ (coordinateF t) 0)
    (lev : Hit Γ (ex (level t.succ 0)) 296)
    (i : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (n : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^148) := by
  have u : Rank.Top Γ t := ⟨k,ct,lev⟩
  apply pad (d:=2^120+48*4) _ (by decide)
  apply u.room Rank.Steps.nil (pad i (by decide)) w 4
  intro k' Δ σ f top r steps j'
  exact Rank.finish top steps j' (h.map f) (Force.carry f l)
    (Rank.carryIn f m) (Rank.carryIn f n)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
