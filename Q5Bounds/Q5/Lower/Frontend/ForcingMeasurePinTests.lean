import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinForward

/-! # Specializing the pin inputs from the original scope

The signed transport and lifting inputs can each be proved once as a
formula in Γ. Their hypotheses are specialized after weakening, even
when the condition and its image are introduced by later binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private def twoMore : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ

def action (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n)
    (a : HF.Formula r) : HF.Formula n :=
  .all (.all (.imp (valid (E.map twoMore) 1) (.imp (entry e.succ.succ 1 0)
    (.imp (tr (E.map twoMore) 1 (twoMore ∘ σ) a)
      (tr (F.map twoMore) 0 (twoMore ∘ τ) a)))))

def liftLaw (E F : Site n) (q c : Fin n) : HF.Formula n :=
  .all (.imp (valid (E.map Fin.succ) 0) (.imp (edge (E.map Fin.succ) 0 c.succ)
    (joint (F.map Fin.succ) q.succ 0)))

def carrierLaw (E F : Site n) (e : Fin n) : HF.Formula n :=
  .all (.all (.imp (valid (E.map twoMore) 1) (.imp (entry e.succ.succ 1 0)
    (valid (F.map twoMore) 0))))

theorem actionDepth (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n)
    (a : HF.Formula r) : depth (action E F e σ τ a) ≤ 91 + 4 * depth a := by
  have s : depth (tr (E.map twoMore) 1 (twoMore ∘ σ) a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound ..
  have t : depth (tr (F.map twoMore) 0 (twoMore ∘ τ) a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound ..
  have u : depth (entry e.succ.succ 1 0) = 24 := rfl
  simp only [action,depth,valid,u]
  omega

variable {k : Nat}

theorem Moves.ofAction (x : Pf Γ (action E F e σ τ a) k) (sm : depth a ≤ 2^220+1)
    (cost : k+7 ≤ h) (large : 2*T ≤ h) : Moves Γ E F e σ τ a h := by
  intro l Λ g i d y vd dy yes
  have small : price (action E F e σ τ a) ≤ K := by
    have t := actionDepth E F e σ τ a
    unfold price K
    omega
  have v := (carry i x).specialise d small
  have u := v.specialise y (by
    simp only [action,price,depth] at small ⊢
    omega)
  simp only [rename,tr,Line.Ground.renameTranslate] at u
  have law : Pf Λ ((valid (E.map g) d).imp ((entry (g e) d y).imp
      ((tr (E.map g) d (g ∘ σ) a).imp (tr (F.map g) y (g ∘ τ) a)))) (k+4) := u
  exact Force.pad (Force.ap (Force.ap (Force.ap law vd) dy) yes) (by unfold T at *; omega)

theorem Refine.ofLaw (x : Pf Γ (liftLaw E F q c) k)
    (cost : k+4 ≤ h) (large : 2*T ≤ h) : Refine Γ E F q c h := by
  intro l Λ g i d vd dc
  have u := (carry i x).specialise d (of_decide_eq_true rfl)
  have law : Pf Λ ((valid (E.map g) d).imp ((edge (E.map g) d (g c)).imp
      (joint (F.map g) (g q) d))) (k+2) := u
  exact Force.pad (Force.ap (Force.ap law vd) dc) (by unfold T at *; omega)

theorem Preserves.ofLaw (x : Pf Γ (carrierLaw E F e) k)
    (cost : k+6 ≤ h) (large : 2*T ≤ h) : Preserves Γ E F e h := by
  intro l Λ g i d y vd dy
  have u := ((carry i x).specialise d (of_decide_eq_true rfl)).specialise y
    (of_decide_eq_true rfl)
  have law : Pf Λ ((valid (E.map g) d).imp ((entry (g e) d y).imp
      (valid (F.map g) y))) (k+4) := u
  exact Force.pad (Force.ap (Force.ap law vd) dy) (by unfold T at *; omega)

/-- All non-site inputs are deductions before the negative condition is
introduced. The early carrier only needs some linked object y. -/
theorem backwardSaved {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
    (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) (R S : Fin n)
    (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (im : Pf Γ (entry (α 5) (α 3) y) k)
    (meet : Pf Γ (liftLaw (sourceSite α R S) (targetSite α) q c) k)
    (signed : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ (N a)) k)
    (sm : depth a ≤ 2^220) (cost : k+8 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) :=
  backwardAt i info R S early vq qp vc im cost (Refine.ofLaw meet (by omega) large)
    (Moves.ofAction signed (by simp only [depth]; omega) (by omega) large) sm large yes

/-- Forward transport uses the positive action and the carrier image
law. It does not need the projection lifting law. -/
theorem forwardSaved {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
    (i : Force.extend α (HeadSite.expanded Ω) Γ) (info : SiteInfo Ω) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (im : Pf Γ (entry (α 5) (α 3) y) k)
    (ok : Pf Γ (carrierLaw (sourceSite α R S) (targetSite α) (α 5)) k)
    (pos : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (cost : k+8 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) :=
  forwardAt i info R S vq qp vc qc im cost (Preserves.ofLaw ok (by omega) large)
    (Moves.ofAction pos (by omega) (by omega) large) sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
