import Q5Bounds.Q5.Lower.Frontend.CodeDecide

/-! # Projections and existential use at a forcing site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {P Q : HF.Formula r}

/-- Use stability with the height of the individual formula. -/
theorem smallStable (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (a : Pf Γ (tr w p σ (N (N P))) d) :
    Pf Γ (tr w p σ P) (max d T + 80100) := by
  have h : depth (N (N P)) ≤ B+4 := by simp only [depth,B]; omega
  have i : depth P ≤ B := s.trans (by decide)
  apply pad (feed (σ:=σ) L (pad v (by decide)) h (i.trans (by omega)) a
    (fun laws live test => Force.stable laws live i test)) (by omega)

private theorem limit (s : depth P ≤ 1000) (t : depth Q ≤ 1000) :
    depth (N (P.imp (N Q))) ≤ B+3 := by simp only [depth,B]; omega

theorem firstAt (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (t : depth Q ≤ 1000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ P) (max d T + 81000) := by
  have h := limit s t
  apply pad (smallStable L v s (d:=max d T + 100) ?_) (by omega)
  apply pad (belowI (a:=N P) (b:=.bot) (d:=max d T+80)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+60) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+40)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r yes
    have bad := contradict s vz r (carryTr j no) yes
    apply pad (belowI (a:=Q) (b:=.bot) (d:=517)
      (by simp only [depth,B]; omega) ?_) (by unfold T; omega)
    intro _ _ _ k' _ _ _ _
    exact carry k' bad
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

theorem secondAt (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (s : depth P ≤ 1000) (t : depth Q ≤ 1000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ Q) (max d T + 91000) := by
  have h := limit s t
  apply pad (smallStable L v t (d:=max d T + 10200) ?_) (by omega)
  apply pad (belowI (a:=N Q) (b:=.bot) (d:=max d T+10180)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+10100) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+10000)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r _
    have cap : depth (N Q) ≤ B+3 := by simp only [depth,B]; omega
    exact pad (down (Force.Laws.map L (comp i j)) cap
      (pad (carryValid j vq) (by decide)) (pad vz (by decide))
      (pad r (by decide)) (carryTr j no)) (by simp only [depth,T]; omega)
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

end Q5Bounds.Frontend.SetProof.Decide
end
