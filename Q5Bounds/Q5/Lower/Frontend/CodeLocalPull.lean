import Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

/-! # Pulling a witness into a named level -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

variable {r h : Nat} {Γ : Assumptions inputScope}
  {x y w z : Raw inputScope} {P : HF.Formula 2}

abbrev low : Pred inputScope := below top (old cutoff)
abbrev right (P : HF.Formula 2) (x : Raw inputScope) :=
  bounded cutoff (evidence (guard (top : Raw (.raw :: inputScope))) (payload P x))
abbrev covers (z : Raw inputScope) : Form inputScope :=
  (low.imp ((guard top).imp (boundMem z))).forallFreeTop Kind.raw

theorem receive (hp : GraphKit.depth P ≤ 620)
    (f : Deduction Γ (find P x) r h)
    (law : Deduction Γ (localize P x) r h) :
    Deduction Γ (right P x) (max r 2518) (max h 24 + 2) := by
  rw [find_eq] at f
  rw [localize_eq] at law
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 2498 := by decide
  have v := packCost (Γ := Γ) g (payloadRank P x hp)
  exact (law.mp (v.mp f)).enlarge (by omega) (by omega)

theorem code (hp : GraphKit.depth P ≤ 620) (lo : 2498 ≤ r)
    (d : Deduction Γ (covers z) r h) (a : Deduction Γ (right P x) r h) :
    Deduction Γ (inside P x z) (r+24) (h+25) := by
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 2498 := by decide
  have mem := sendCost (Γ := Γ) (g.trans lo) ((payloadRank P x hp).trans lo)
    ((show formulaRank low ≤ 2498 by decide).trans lo)
    ((memberRank z).trans (le_trans (by decide : 18 ≤ 2498) lo)) d
  rw [inside_eq]
  exact (mem.mp a).enlarge (by omega) (by omega)

theorem across {F : Ctx} {Δ : Assumptions F} {a b : Form F}
    (ra : formulaRank a ≤ 2520) (rb : formulaRank b ≤ 2520)
    (m : Deduction Δ (a.iff b) r h) (d : Deduction Δ a r h) :
    Deduction Δ b (max 2530 r) (h+2) := by
  obtain ⟨u,ur,uh⟩ := m
  obtain ⟨v,vr,vh⟩ := d
  refine ⟨u.forward.mp v,?_,?_⟩
  · rw [Proof.rank,rank_forward]
    simp only [formulaRank]
    omega
  · rw [height,height_forward]
    omega

theorem back {F : Ctx} {Δ : Assumptions F} {a b : Form F}
    (ra : formulaRank a ≤ 2520) (rb : formulaRank b ≤ 2520)
    (m : Deduction Δ (a.iff b) r h) (d : Deduction Δ b r h) :
    Deduction Δ a (max 2530 r) (h+2) := by
  apply (m.backward.mp d).enlarge
  · simp only [formulaRank]
    omega
  · omega

theorem pull {Γ : Assumptions inputScope} (hp : GraphKit.depth P ≤ 620)
    (lo : 5961 ≤ r) (hh : 118 ≤ h)
    (shift : Deduction Γ ((find P x).iff (find P y)) r h)
    (shrink : Deduction Γ (localize P y) r h)
    (level : Deduction Γ (covers z) r h)
    (move : Deduction Γ ((inside P x w).iff (inside P y z)) r h)
    (yes : Deduction Γ (find P x) r h) :
    Deduction Γ (inside P x w) (r+24) (h+31) := by
  have up := across (findRank _ _ hp) (findRank _ _ hp) shift yes
  have got := receive hp (up.enlarge (by omega : max 2530 r ≤ r) le_rfl)
    (shrink.enlarge le_rfl (by omega))
  have small : Deduction Γ (right P y) r (h+4) := got.enlarge (by omega) (by omega)
  have down := code hp (by omega : 2498 ≤ r) (level.enlarge le_rfl (by omega)) small
  exact (back (insideRank _ _ _ hp) (insideRank _ _ _ hp)
    (move.enlarge (by omega) (by omega)) down).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
