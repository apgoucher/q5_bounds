import Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness

/-! # Density below a forced predecessor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

variable {t u v j : Fin n}

theorem liftFalse (i : Force.extend f Γ Δ)
    (h : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T) :
    Pf Δ (tr (w.map f) (f t) (Fin.cases (f b) (f ∘ σ)) (N φ)) T := by
  rw [← mapCases]
  exact carryTr i h

theorem expandSmall {a : HF.Formula n} (x : Pf Γ a 512) : Pf Γ a T :=
  pad x (by decide)

/-- At the last condition, the child hypothesis applies to the *original*
live predecessor, even though the two child witnesses need not be live. -/
theorem refuteAt (_a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vv : Pf Γ (valid w v) 512) (vt : Pf Γ (edge w v t) (T+5))
    (vq : Pf Γ (edge w v q) (T+25))
    (act : Pf Γ (Atoms.EqLogic.active w v z x) 512) (eq : Pf Γ (eqAt w v b z) (T+6)) :
    Pf Γ .bot (T+50) := by
  have yes := specializeClaim (e:=T+25) hh (specializeChild hh c act)
    (pad vv (by decide)) vq (pad nb (by decide)) (pad eq (by decide))
  have small : depth (N φ) ≤ B+4 := by
    unfold F at hh
    simp only [depth,B]
    omega
  have bad := Force.mp (a:=φ) (b:=.bot) small no
    (pad vv (by decide)) (pad vt (by decide)) yes
  exact pad bad (by decide)

theorem secondWitness (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vq : Pf Γ (valid w q) T) (vt : Pf Γ (valid w t) T) (vu : Pf Γ (valid w u) 512)
    (ut : Pf Γ (edge w u t) 512) (uq : Pf Γ (edge w u q) (T+20))
    (eq : Pf Γ (eqAt w u b j) 512) (mem : Pf Γ (memAt w u j x) (T+20)) :
    Pf Γ .bot (T+220) := by
  have self := Force.self a.order (expandSmall vu)
  apply pad (witness (k:=T+50) mem (pad (expandSmall vu) (by decide)) self ?_) (by decide)
  intro m Δ f i v z vv v_u act e
  have g := a.map i
  have eq' := descendEq g (carryValid i vu) vv v_u (carryEq i eq)
  have b_z := combineEq g vv eq' e
  have v_t := chain g (carryValid i vt) (expandSmall (carryValid i vu))
    (expandSmall vv) v_u (carryEdge i ut)
  have v_q := chain g (carryValid i vq) (expandSmall (carryValid i vu))
    (expandSmall vv) v_u (carryEdge i uq)
  exact refuteAt g hh (carryChildren i c) (carryName i nb) (liftFalse i no) vv
    (pad v_t (by decide)) (pad v_q (by decide)) act b_z

theorem firstWitness (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (no : Pf Γ (tr w t (Fin.cases b σ) (N φ)) T)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (vs : Pf Γ (valid w s) T) (vt : Pf Γ (valid w t) T)
    (pq : Pf Γ (edge w p q) 512) (sp : Pf Γ (edge w s p) T) (ts : Pf Γ (edge w t s) T)
    (eq : Pf Γ (eqAt w p y x) 512) (mem : Pf Γ (memAt w s b y) T) :
    Pf Γ .bot (T+400) := by
  have tp := chain a (expandSmall vp) vs vt ts sp
  apply pad (witness (k:=T+220) mem vt ts ?_) (by decide)
  intro m Δ f i u j vu ut act e
  have g := a.map i
  have up := chain g (expandSmall (carryValid i vp)) (carryValid i vt) (expandSmall vu)
    ut (carryEdge i tp)
  have uq := chain g (carryValid i vq) (expandSmall (carryValid i vp)) (expandSmall vu)
    up (carryEdge i pq)
  have jx := includeChild g (carryValid i vp) vu up (carryEq i eq) act
  exact secondWitness g hh (carryChildren i c) (carryName i nb) (liftFalse i no)
    (carryValid i vq) (carryValid i vt) vu ut (pad uq (by decide)) e (pad jx (by decide))

/-- Open a hypothetical negation one condition lower. This proves the
double negation with only a constant height increment before the cut. -/
theorem forceBeforeAt (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512) (nb : Pf Γ (named w b) T)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (vs : Pf Γ (valid w s) T)
    (pq : Pf Γ (edge w p q) 512) (sp : Pf Γ (edge w s p) T)
    (eq : Pf Γ (eqAt w p y x) 512) (mem : Pf Γ (memAt w s b y) T) :
    Pf Γ (tr w s (Fin.cases b σ) φ) (D-100) := by
  have i := Force.intoBelow Γ w s (Fin.cases b σ) (N φ)
  have no := Force.topForced Γ w s (Fin.cases b σ) (N φ)
  rw [mapCases] at no
  have refuted := firstWitness (a.map i) hh (carryChildren i c) (carryName i nb) no
    (carryValid i vq) (carryValid i vp) (carryValid i vs)
    (Force.topValid Γ w s (Fin.cases b σ) (N φ)) (carryEdge i pq) (carryEdge i sp)
    (Force.topEdge Γ w s (Fin.cases b σ) (N φ)) (carryEq i eq) (carryMem i mem)
  have sm : depth φ ≤ B := hh.trans (by decide)
  have sn : depth (N (N φ)) ≤ B+4 := by simp only [depth]; omega
  have nn := Force.impI (Γ:=Γ) (w:=w) (p:=s) (σ:=Fin.cases b σ)
    (a:=N φ) (b:=.bot) sn refuted
  have yes := Force.feed (a:=φ) (σ:=Fin.cases b σ) (d:=T+80*depth φ+80)
    a.order vs sn (by omega) nn (fun l v h => Force.stable l v sm h)
  exact pad yes (by unfold F at hh; unfold T D; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
