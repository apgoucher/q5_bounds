import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows

/-! # The empty initial head is a raw condition -/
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
open GraphKit.Orders (regularF)
variable {s r : Fin n}

private theorem impossible (no : Pf Γ .bot d) : Goal Γ Q (d+10) := by
  intro s
  apply (extra (Force.N Q) no).impI.classical.enlarge _ le_rfl
  simp only [price,Force.K,depth]; omega

private theorem firstBound (r : Pf Γ (regularF τ) 24) :
    Hit Γ (ex (.mem 0 τ.succ)) 72 := by
  have t := Hit.mk r (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at t
  exact t.right.left

private theorem noRows (h : Pf Γ (empty H) 0) (τ β : Fin n) :
    Goal Γ (rank H τ β) 100 := by
  let P := HF.Formula.mem 0 H.succ
  let U := inLevelF 0 τ.succ
  have z : Hit Γ (.all (Force.N P)) 0 := ⟨h,of_decide_eq_true rfl⟩
  exact ((impossible (Q:=inLevelF 0 β.succ) (extra U z.fresh.start.pf)).imp.imp.all).raise
    (by decide)

private theorem noIndex (h : Pf Γ (empty H) 0) (r : Pf Γ (hasF H τ i x a) 0) (β : Fin n) :
    Pf Γ (.mem i β) 96 := by
  let P := andF (.mem 0 H.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  have u : Hit Γ (ex P) 0 := ⟨r,of_decide_eq_true rfl⟩
  have v : Hit Γ (.all (Force.N (.mem 0 H.succ))) 0 := ⟨h,of_decide_eq_true rfl⟩
  have bad := (v.fresh.under P).ap u.opened.left.pf
  exact pad (u.elim (p:=.mem i β) (impossible bad.pf) (of_decide_eq_true rfl)) (by decide)

private theorem noIndices (h : Pf Γ (empty H) 0) (τ β : Fin n) :
    Goal Γ (idx H τ β) 120 := by
  let P := hasF H.succ.succ.succ τ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let i := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have b := noIndex (H:=H.succ.succ.succ) (τ:=τ.succ.succ.succ) (i:=2) (x:=1) (a:=0)
    (carry i h) (get List.mem_cons_self) β.succ.succ.succ
  exact (done b).imp.all.all.all.raise (by decide)

private theorem emptyRanks (h : Pf Γ (empty H) 0) (r : Pf Γ (regularF τ) 24) :
    Goal Γ (ranks H τ) 184 := by
  have m := firstBound r
  refine m.elim (p:=ranks H τ) (e:=136) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness 0
  rw [Line.rename_and,renRank]
  exact (done m.opened.pf).leftRight
    (noRows (H:=H.succ) (carry (added (.mem 0 τ.succ) Γ) h) τ.succ 0)

private theorem emptyIndices (h : Pf Γ (empty H) 0) (c : Pf Γ (coordinateF τ) 0) :
    Goal Γ (Order.Compose.indices H τ) 204 := by
  have m := firstBound (regularAt c)
  refine m.elim (p:=Order.Compose.indices H τ) (e:=156) ?_
  rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness 0
  rw [Line.rename_and,renIdx]
  exact (done m.opened.pf).leftRight
    (noIndices (H:=H.succ) (carry (added (.mem 0 τ.succ) Γ) h) τ.succ 0)

theorem emptyRaw (h : Pf Γ (empty H) 0) : Pf Γ (raw H) 360 := by
  have z : Hit Γ (.all (Force.N (.mem 0 H.succ))) 0 := ⟨h,of_decide_eq_true rfl⟩
  have emptyTypes : Goal Γ (allTyped H) 19 :=
    (impossible (Q:=hasType 0) z.fresh.start.pf).imp.all
  let r := added (regularF 0) Γ
  let c := added (coordinateF 0) Γ
  have a := emptyRanks (H:=H.succ) (τ:=0) (carry r h) (get List.mem_cons_self)
  have b := emptyIndices (H:=H.succ) (τ:=0) (carry c h) (get List.mem_cons_self)
  have small := Order.Compose.small (depthRaw H)
  rw [rawEq] at small ⊢
  exact pad (emptyTypes.leftRight (a.imp.all.leftRight b.imp.all) small) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
