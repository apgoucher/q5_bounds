import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSite
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Membership in the carrier and in the relation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF carrierF edgeF setF dep_relation dep_edge dep_set)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {s C D : Fin n}

theorem room {P : HF.Formula n} (h : depth P ≤ 430) : price P + 64 ≤ K :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24) 64).trans
    (by decide)

theorem fits {P : HF.Formula n} (h : depth P ≤ 430) : price P ≤ K :=
  (Nat.le_add_right _ 64).trans (room h)

private theorem spec {P : HF.Formula 2}
    (t : Pf Γ (describes P C s) 128) (x : Fin n) (r : depth P ≤ 420) :
    Pf Γ ((HF.Formula.mem x C).imp (rename (two x s) P)) 154 ∧
    Pf Γ ((rename (two x s) P).imp (.mem x C)) 154 := by
  have a := t.specialise x (fits (dep_set P r))
  have b : Pf Γ (andF ((HF.Formula.mem x C).imp (rename (two x s) P))
      ((rename (two x s) P).imp (.mem x C))) 130 := by
    simp only [Line.rename_and,rename,Line.rename_comp,SetArithmetic.two_map] at a
    exact a
  have h : price (andF ((HF.Formula.mem x C).imp (rename (two x s) P))
      ((rename (two x s) P).imp (.mem x C))) ≤ K := by
    apply fits
    simp only [depth_and,depth,depth_rename]
    omega
  exact ⟨b.left h,b.right h⟩

theorem Frame.diagonal (a : Frame Γ s C D) (x : Fin n)
    (v : HF.Formula.mem x C ∈ Γ) : Pf Γ (relationF s x x) 160 := by
  have r : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have t := (spec a.carrier x r).1
  rw [renameCarrier] at t
  exact pad (ap t (get (d:=0) v)) (by decide)

theorem Frame.inEdges (a : Frame Γ s C D) (z : Fin n) :
    Pf Γ ((ex (ex (body s z))).imp (.mem z D)) 154 := by
  have t := (spec a.edges z dep_edge).2
  rw [renameEdge] at t
  exact t

theorem Frame.fromEdges (a : Frame Γ s C D) (z : Fin n) :
    Pf Γ ((HF.Formula.mem z D).imp (ex (ex (body s z)))) 154 := by
  have t := (spec a.edges z dep_edge).1
  rw [renameEdge] at t
  exact t

end Q5Bounds.Frontend.SetProof.Order
end
