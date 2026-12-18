import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows

/-! # Applying the support of a mixed set at its own upper level

Separation already placed every member in the upper level. Applying
the raw rank clause there gives one lower level for all members, as
required by the hierarchy equation for the set itself.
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

private theorem membersLow (levelAt : Pf Γ (level δ V) 0)
    (h : Pf Γ (spec M V H B D η e) 0) (u : Hit Γ (rank M δ r) 24) :
    Pf Γ (bounded M r) 96 := by
  let P := HF.Formula.mem 0 M.succ
  have j := added P Γ
  have v := carry j levelAt
  have g := carry j h
  rw [renLevel] at v
  rw [specMap] at g
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have l := inOfMem v (((atRow g 0).left.ap w).left.pf)
  have q := ((u.fresh.under P).ap w).ap l
  exact pad ((done q.pf).imp.all (Order.Compose.small (boundedDepth ..))) (by decide)

theorem mixedRank (k : Ground Γ) (reg : Pf Γ (regularF δ) 0)
    (levelAt : Pf Γ (level δ V) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (r : Pf Γ (raw M) d) : Pf Γ (inLevelF M δ) (max d (2^100)+512) := by
  have lev : Hit Γ (ex (level δ.succ 0)) 12 := by
    have z : depth (ex (level δ.succ 0)) ≤ 430 := by
      rw [depth_ex]
      have l := levelDepth δ.succ 0
      omega
    refine ⟨Goal.witness (P:=level δ.succ 0) V ?_ z,z⟩
    rw [renLevel]
    exact done levelAt
  have a := (Hit.mk r (Order.Compose.small (depthRaw ..))).ranksAt reg
  let P := andF (.mem 0 δ.succ) (rank M.succ δ.succ 0)
  let i := added P Γ
  have v := carry i levelAt
  have g := carry i h
  rw [renLevel] at v
  rw [specMap] at g
  have b := lowerOfBound a.opened.left.pf (membersLow (r:=0) v g a.opened.right)
  have l : Pf Γ (lowerBound M δ) (max (max (d+50) 0+1) 132+48) := by
    refine a.elim (e:=132) ?_ (Order.Compose.small (lowerDepth ..))
    rw [renLower]
    exact done b
  exact pad (fromLower k (ordOfReg (pad reg (by decide))) lev l) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
