import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndex

/-! # The index clause of mixed raw support -/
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
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem indexBound (E : EqEnv Γ) (ord : Pf Γ (ordinalFormula θ) 48)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24) (next : Pf Γ (.mem β θ) 24)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Covers Γ true B D η e θ β) :
    Goal Γ (Order.Compose.indices M θ) (2^235+50) := by
  let P := hasF M.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have o := carry u (ordinalDown ord next)
  have h := carry u mix
  have t := old.map u
  rw [renOrd] at o
  rw [specMap] at h
  rw [renIdx] at t
  have v := mixedIndex (x:=1) (j:=2) (a:=0) (E.map u) o t (carry u prev) h (c.map u)
    (get List.mem_cons_self)
  apply Goal.witness (P:=andF (.mem 0 θ.succ) (idx M.succ θ.succ 0)) β
  rw [Line.rename_and,renIdx]
  exact (done next).leftRight (done v).imp.all.all.all

theorem mixedIndices (E : EqEnv Γ) (co : Pf Γ (coordinateF θ) 0)
    (old : Hit Γ (Order.Compose.indices H θ) 123)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Common Γ B D η e) :
    Goal Γ (Order.Compose.indices M θ) (2^240) := by
  let P := andF (.mem 0 θ.succ) (idx H.succ θ.succ 0)
  let i := added P Γ
  have r := carry i co
  rw [renCoord] at r
  apply Goal.raise (d:=max 123 (2^235+50+2^239)+48) _ (by decide)
  refine old.elim (e:=2^235+50+2^239) ?_
  rw [Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx]
  intro sz
  refine c i true θ.succ 0 r old.opened.left.pf (Q:=Order.Compose.indices M.succ θ.succ)
    (d:=2^235+50) sz ?_
  intro m Δ f u β top hi cov
  have j := Force.comp i u
  have o := carry j (ordOfReg (regularAt co))
  have h := carry j mix
  have t := old.opened.right.map u
  rw [renOrd] at o
  rw [specMap] at h
  rw [renIdx] at t
  have l := indexBound (E.map j) o t hi top h cov
  have q : depth (Order.Compose.indices (f M.succ) (f θ.succ)) ≤ 430 :=
    of_decide_eq_true rfl
  exact l q

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
