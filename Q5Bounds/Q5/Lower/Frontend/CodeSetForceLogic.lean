import Q5Bounds.Q5.Lower.Frontend.CodeSetForceStable
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

/-! # Classical forcing of an open, bounded derivation -/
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

/-- Cut the incoming proof in once, so its height is never charged at every binder. -/
theorem persistBound {base cap : Nat} (size : cap ≤ B)
    (enough : T+9*cap+20 ≤ base) : PersistAt base cap := by
  intro r n Γ w p q σ a h laws small hp hq link large premise
  have room : depth a ≤ B+3 := (small.trans size).trans (Nat.le_add_right B 3)
  have step := feed (a:=a) (σ:=σ) (d:=max T T + 9*depth a+20)
    laws hq (room.trans (by omega)) (room.trans (by omega)) premise
    (fun l v i => down l room (hp.weaken (fun _ hu => .tail _ hu)) v
      (pad (link.weaken (fun _ hu => .tail _ hu)) (by omega)) i)
  exact pad step (by omega)

theorem dneBound {base cap : Nat} (size : cap ≤ B)
    (enough : T+80*cap+80 ≤ base) : DNEAt base cap := by
  intro r n Γ w p σ a h laws small hp large premise
  have room : depth a ≤ B := small.trans size
  have nn : depth (N (N a)) ≤ B+4 := by simp only [depth]; omega
  have step := feed (a:=a) (σ:=σ) (d:=T+80*depth a+80)
    laws hp nn (by omega) premise (fun l v i => stable l v room i)
  exact pad step (by omega)

theorem persistAt {base : Nat} (enough : logicMin ≤ base) : PersistAt base :=
  persistBound (cap:=2^246) (by decide) (le_trans (by decide) enough)

theorem dneAt {base : Nat} (enough : logicMin ≤ base) : DNEAt base :=
  dneBound (cap:=2^246) (by decide) (le_trans (by decide) enough)

/-- Every operation on a compound formula follows from the atomic site laws. -/
theorem logic : Logic :=
  ⟨persistAt (by decide), dneAt (by decide)⟩

/-- Fixed arithmetic tests can start at twice the height of the site laws. -/
theorem forceEquation {h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {σ : Fin m → Fin n} (a : Deriv Δ φ k d) (room : k ≤ 4*2^220)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^220) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2*T ≤ h) :
    Pf Γ (tr w p σ φ) (h+20*d) :=
  forceFromBound (cap:=2^220) (base:=2*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    a room hyps laws validity names facts large

theorem forceEquationBudget {h : Nat} {Δ : List (HF.Formula m)} {φ : HF.Formula m}
    {σ : Fin m → Fin n} (a : Deriv Δ φ k d) (room : k ≤ 4*2^220) (ht : d ≤ 2^220)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^220) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) h) (large : 2*T ≤ h) :
    Pf Γ (tr w p σ φ) (h+T) :=
  pad (forceEquation a room hyps laws validity names facts large) (by unfold T; omega)

/-- A decoder deduction of height at most 2^245 leaves 5*2^246 for the
remaining work inside the local fact budget, including witness elimination. -/
theorem forceDecoder {Δ : List (HF.Formula m)} {φ : HF.Formula m} {σ : Fin m → Fin n}
    (a : Deriv Δ φ k d) (room : k ≤ 4*2^246) (ht : d ≤ 2^245)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) logicMin) :
    Pf Γ (tr w p σ φ) (91*2^246) := by
  apply pad (forceFromAt (base:=logicMin) (by decide) (persistAt le_rfl) (dneAt le_rfl)
    a room hyps laws validity names facts le_rfl)
  unfold logicMin
  omega

/-- Reuse a bounded open deduction with headroom for the outer witness
block. Neither assumptions nor live names need to be closed. -/
theorem forceBudget {Δ : List (HF.Formula m)} {φ : HF.Formula m} {σ : Fin m → Fin n}
    (a : Deriv Δ φ k d) (room : k ≤ 4*2^246) (ht : d ≤ 2^246)
    (hyps : ∀ u ∈ Δ, depth u ≤ 2^246) (laws : Laws Γ w)
    (validity : Pf Γ (valid w p) T) (names : ∀ i, Pf Γ (named w (σ i)) T)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) floorHeight) :
    Pf Γ (tr w p σ φ) (116*2^246) := by
  apply pad (forceFrom logic a room hyps laws validity names facts le_rfl)
  unfold floorHeight
  omega

end Q5Bounds.Frontend.SetProof.Force
end
