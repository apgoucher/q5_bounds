import Q5Bounds.Q5.Lower.Frontend.CodeForceStep
import Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
import Q5Bounds.Q5.Lower.Frontend.CodeForceAll
import Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish

/-! # Priced membership induction and specialisation of a forced row -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)
open GraphKit (depth)

variable {k d r : Nat} {F : Ctx} {Γ : Assumptions F}

def atNames (φ : HF.Formula r) (v : Fin (r+4) → Raw F) :=
  read (Restricted.test atomic φ) v

/-- The costs here include the specialisation of the forced formula. -/
private theorem cutRank (φ : HF.Formula r) (v : Fin (r+4) → Raw F)
    (room : 363 + 16 * depth φ ≤ k) :
    max k (formulaRank (atNames φ v) + 1) ≤ k := by
  have h : formulaRank (atNames φ v) ≤ 362 + 16 * depth φ := forceRank φ v
  omega

structure Live (Γ : Assumptions F) (N x : Raw F) (k d : Nat) : Prop where
  valid : Deduction Γ (guard x) k d
  mem : Deduction Γ (read (.mem 0 1) (two x N)) k d

def allCost (B : HF.Formula 1) := 363 + 16 * (depth (lineF B) + 7)

/-- Use set induction at the original condition, then call the result
with the row index, formula and assignment in that order. -/
theorem closeAt (B : HF.Formula 1) (v : Fin 9 → Raw F) {i a σ : Raw F}
    (room : allCost B ≤ k)
    (law : Deduction Γ (atNames (inductionF (invariantF B)) v) k d)
    (step : Deduction Γ (atNames (progressiveF (invariantF B)) v) k d)
    (g : Deduction Γ (guard (v 0)) k d)
    (c : Deduction Γ (read (.mem 0 1) (two (v 0) (v 1))) k d)
    (e : Deduction Γ (read (entry 0 1 2) (three (v 2) (v 0) (v 0))) k d)
    (I : Live Γ (v 3) i k d) (A : Live Γ (v 3) a k d) (S : Live Γ (v 3) σ k d) :
    Deduction Γ (atNames (.imp (premise B) response)
      (insert (insert (insert v i) a) σ ∘ onNames rotate)) k (d+14) := by
  unfold allCost at room
  have all : Deduction Γ (atNames (.all (invariantF B)) v) k (d+5) :=
    (forceMPAt (progressiveF (invariantF B)) (.all (invariantF B)) v law step g c e).enlarge
      (cutRank (inductionF (invariantF B)) v (by
        rw [depth_induction,invariantF,depth,depth]; exact room)) le_rfl
  have first : Deduction Γ (atNames (invariantF B) (insert v i)) k (d+8) :=
    (forceAllAt (invariantF B) v i all (I.valid.enlarge le_rfl (by omega))
      (I.mem.enlarge le_rfl (by omega))).enlarge (cutRank (.all (invariantF B)) v (by
        rw [invariantF,depth,depth,depth]; omega)) le_rfl
  have second : Deduction Γ (atNames (.all (lineF B)) (insert (insert v i) a)) k (d+11) :=
    (forceAllAt (.all (lineF B)) (insert v i) a first (A.valid.enlarge le_rfl (by omega))
      (A.mem.enlarge le_rfl (by omega))).enlarge (cutRank (invariantF B) (insert v i) (by
        rw [invariantF,depth,depth]; omega)) le_rfl
  have third : Deduction Γ (atNames (lineF B) (insert (insert (insert v i) a) σ)) k (d+14) :=
    (forceAllAt (lineF B) _ σ second (S.valid.enlarge le_rfl (by omega))
      (S.mem.enlarge le_rfl (by omega))).enlarge (cutRank (.all (lineF B)) _ (by
        rw [depth]; omega)) le_rfl
  rw [atNames,lineF,renamedTest,read_rename] at third
  exact third

private theorem cover {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    allCost B ≤ 2^256 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (depth_line h) 7)) 363)
    (by decide : 363 + 16 * (2^250 + 970 + 7) ≤ 2^256)

theorem paid : allCost acceptable ≤ 2^256 := cover acceptable_depth

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
