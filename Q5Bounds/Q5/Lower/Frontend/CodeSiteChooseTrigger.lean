import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows

/-! # Firing the mixed guard

The later source row and the selector determine a strengthened row
of the mixed set. A common refinement of the two guard conditions
fires that exact row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit
open Force (Pf carry ap)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

theorem withInserted (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ b w, Pf Δ (unionF (j a) (j p) b) 0 →
      Pf Δ (inLevelF b (j τ)) 0 → Pf Δ (rowF w (j τ) (j i) (j x) b) 0 →
      Pf Δ (.mem w (j M)) 255 → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^180) := by
  refine Joint.GuardRow.withGuardedRow laws pair un K W lt ix nx na np sz ?_
  intro m Δ j ext b w union ib row vw
  have o := carry ext h
  rw [specMap] at o
  have r : Guard Δ (j B) (j D) (j η) (j e) w (j p) (j y) (j τ) (j i) (j x) (j a) b 0 :=
    ⟨carry ext hp,carry ext hy,carry ext link,carry ext later,carry ext src,union,row⟩
  exact body ext b w union ib row (insert o vw r)

theorem contain (live : Pf Γ (.mem w M) d) (row : Pf Γ (rowF w τ i x b) 0) :
    Pf Γ (hasF M τ i x b) (d+36) := by
  refine Goal.witness (P:=andF (.mem 0 M.succ) (rowF 0 τ.succ i.succ x.succ b.succ))
    (d:=d+24) w ?_ (of_decide_eq_true rfl)
  rw [Line.rename_and,rename,renRow]
  exact ((done live).leftRight (done row)).raise (by omega)

theorem fireGuard (hist : Pf Γ (Order.history g δ) 0) (lt : Pf Γ (.mem τ δ) 0)
    (tp : Pf Γ (stepF g τ t p) 0) (ta : Pf Γ (stepF g τ t a) 0)
    (union : Pf Γ (unionF a p b) 0) (ib : Pf Γ (inLevelF b τ) 0)
    (live : Pf Γ (hasF M τ i x b) d) : Pf Γ (fires g M τ t i x) (max d (2^170+1)+36) := by
  have low := Joint.GuardRow.below (Joint.GuardRow.covered union) ib ta tp
  have triple := ((Joint.historyRow hist lt t b).right.ap low).pf
  refine Goal.witness (P:=andF (hasF M.succ τ.succ i.succ x.succ 0)
      (tripleF g.succ τ.succ t.succ 0)) (d:=max d (2^170+1)+24) b ?_
    (Order.Compose.small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done live).leftRight (done triple)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
