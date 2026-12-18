import Q5Bounds.Q5.Lower.Frontend.CodeSetForceCases
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceInput

/-! # Stability of the forcing translation -/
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

set_option maxHeartbeats 650000 in
theorem stable (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth a ≤ B) (h : Pf Γ (tr w p σ (N (N a))) T) :
    Pf Γ (tr w p σ a) (T+80*depth a+80) := by
  induction a generalizing n with
  | bot =>
    have yes := impI (w:=w) (p:=p) (σ:=σ) (a:=.bot) (b:=.bot)
      (by simp only [depth]; omega) (topForced Γ w p σ .bot)
    have step := mp (a:=N .bot) (b:=.bot) (by simp only [depth]; omega)
      h (pad live (Nat.le_add_right T 10)) (pad (self laws live) (by omega)) yes
    exact pad step (by omega)
  | eq i j =>
    exact pad (ap (ap (laws.here.regular (.eq i j) p σ) live) h) (by omega)
  | mem i j =>
    exact pad (ap (ap (laws.here.regular (.mem i j) p σ) live) h) (by omega)
  | all u ih =>
    have ι := intoBinder Γ w
    have hu : depth u ≤ B := by rw [depth] at small; omega
    have hd : depth (N (N u)) ≤ B+4 := by simp only [depth]; omega
    have step := feed (σ:=Fin.cases 0 (Fin.succ ∘ σ)) (a:=u) (d:=T+80*depth u+80)
      (laws.map ι) (carryValid ι live) hd (by omega) (allNN laws live small h)
      (fun l v i => ih l v hu i)
    exact pad (allI (by omega) step) (by rw [depth]; omega)
  | imp u v _ ih =>
    have ι := intoBelow Γ w p σ u
    have hv : depth v ≤ B := by rw [depth] at small; omega
    have hd : depth (N (N v)) ≤ B+4 := by simp only [depth]; omega
    have step := feed (σ:=Fin.succ ∘ σ) (a:=v) (d:=T+80*depth v+80)
      (laws.map ι) (topValid Γ w p σ u) hd (by omega) (impNN laws live small h)
      (fun l valid i => ih l valid hv i)
    exact pad (impI (by omega) step) (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.Force
end
