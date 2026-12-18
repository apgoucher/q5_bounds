import Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite

/-! # Persistence of forced formulas under a stronger condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

theorem join {u : Fin n} (laws : Laws Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (hu : Pf Γ (valid w u) T)
    (uq : Pf Γ (edge w u q) T) (qp : Pf Γ (edge w q p) T) :
    Pf Γ (edge w u p) (T+5) :=
  pad (ap (ap (ap (ap (ap (laws.here.trans p q u) hp) hq) hu) uq) qp) (by omega)

/-- A universal adds a binder to the descent proof. An implication
needs only transitivity of the order, even if its arguments are deep. -/
theorem down (laws : Laws Γ w) (bound : depth a ≤ B + 3)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T)
    (qp : Pf Γ (edge w q p) (T+5)) (h : Pf Γ (tr w p σ a) d) :
    Pf Γ (tr w q σ a) (max d T + 9 * depth a + 20) := by
  induction a generalizing n d with
  | bot => exact pad h (by omega)
  | eq i j =>
    have l := laws.here.down (.eq i j) p q σ
    exact pad (ap (ap (ap (ap l hp) hq) qp) h) (by omega)
  | mem i j =>
    have l := laws.here.down (.mem i j) p q σ
    exact pad (ap (ap (ap (ap l hp) hq) qp) h) (by omega)
  | imp a b _ _ =>
    have ι := intoBelow Γ w q σ a
    have v := topValid Γ w q σ a
    have l := ap (ap (ap (ap (ap ((Laws.here (laws.map ι)).trans p.succ q.succ 0)
      (carryValid ι hp)) (carryValid ι hq)) v) (topEdge Γ w q σ a)) (carryEdge ι qp)
    have room : depth (.imp a b) ≤ B+4 := by omega
    have step := mp room (carryTr ι h) (pad v (Nat.le_add_right T 6)) (pad l (by omega))
      (pad (topForced Γ w q σ a) (by omega))
    exact pad (impI room step) (by rw [depth]; omega)
  | all u ih =>
    have ι := intoBinder Γ w
    have room : depth (.all u) ≤ B+4 := by omega
    have child := allE room (carryTr ι h) (topName Γ w)
    have sm : depth u ≤ B+3 := by rw [depth] at bound; omega
    have step := ih (laws.map ι) sm (carryValid ι hp) (carryValid ι hq) (carryEdge ι qp) child
    exact pad (allI room step) (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.Force
end
