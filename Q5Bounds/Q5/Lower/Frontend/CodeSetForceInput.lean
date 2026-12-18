import Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite

/-! # A single use of an expensive forced premise -/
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

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

/-- Once a forcing fact is proved the recursive argument can use it as
a hypothesis. The cost of the proof itself is paid only at this cut. -/
theorem feed {u : HF.Formula s} {τ : Fin s → Fin n} {x : Fin n}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (hu : depth u ≤ B+4) (ha : depth a ≤ B+4)
    (h : Pf Γ (tr w x τ u) e)
    (body : let Δ := tr w x τ u :: Γ
            Laws Δ w → Pf Δ (valid w p) T →
            Pf Δ (tr w x τ u) T → Pf Δ (tr w p σ a) d) :
    Pf Γ (tr w p σ a) (max d e+3) := by
  have ι : extend id Γ (tr w x τ u :: Γ) := by
    intro j hj
    rw [renameId]
    exact .tail _ hj
  have t := body (laws.map ι) (live.weaken (fun _ i => .tail _ i)) (get List.mem_cons_self)
  apply (h.cut t).enlarge _ (by omega)
  have h₁ : depth (tr w x τ u) ≤ 86+4*depth u := Line.Ground.depth_bound ..
  have h₂ : depth (tr w p σ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  rw [price,depth]
  unfold B at ha hu
  unfold K
  omega

end Q5Bounds.Frontend.SetProof.Force
end
