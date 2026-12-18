import Q5Bounds.Q5.Lower.Frontend.CodeFoundationPredicate

/-! # The uses of forced equality in the induction step -/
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

open private Atoms.extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
open Atoms.EqLogic (equation renEquation)

structure Equalities (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p x : Fin n) : Pf Γ ((valid w p).imp (eqAt w p x x)) T
  trans (p x y z : Fin n) : Pf Γ ((valid w p).imp ((eqAt w p x y).imp
    ((eqAt w p y z).imp (eqAt w p x z)))) T

structure Data (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  order : Laws Γ w
  expand : Expansion Γ w
  equal : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Equalities Δ (w.map f)

theorem Data.map (a : Data Γ w) (i : Force.extend f Γ Δ) : Data Δ (w.map f) where
  order := Force.Laws.map a.order i
  expand := Expansion.map a.expand i
  equal j := a.equal (comp i j)

theorem Data.here (a : Data Γ w) : Equalities Γ w :=
  a.equal (Atoms.EqLogic.keep fun _ i => i)

theorem Data.ofFixed {Ω : List (HF.Formula 1)}
    (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) (e : Atoms.EqLaw Ω)
    (h : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T)
    (t : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
      ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T) :
    Data (Prepare.site :: raised Ω) ⟨1,2,3⟩ := by
  refine ⟨laws,?_,?_⟩
  · intro m Δ f i p x y
    have a := carry (Atoms.extension i p p x y) e
    rw [renEquation] at a
    exact a
  · intro m Δ f i
    constructor
    · intro p x
      have a := carry (Atoms.extension i p p x x) h
      rw [rename,renEq] at a
      exact a
    · intro p x y z
      have a := carry (Atoms.extension i p x y z) t
      simp only [rename,renEq] at a
      exact a

theorem chain (a : Data Γ w)
    (vp : Pf Γ (valid w p) T) (vq : Pf Γ (valid w q) T) (vs : Pf Γ (valid w s) T)
    (sq : Pf Γ (edge w s q) d) (qp : Pf Γ (edge w q p) e) :
    Pf Γ (edge w s p) (max T (max d e) + 5) :=
  pad (ap (ap (ap (ap (ap ((Force.Laws.here a.order).trans p q s) vp) vq) vs) sq) qp) (by omega)

theorem descendEq (a : Data Γ w)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (eqAt w q x y) (T+4) :=
  pad (ap (ap (ap (ap ((Force.Laws.here a.order).down (.eq 0 1) p q (two x y)) vp) vq) qp) h)
    (by decide)

theorem combineEq (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (h : Pf Γ (eqAt w p x y) (T+4)) (t : Pf Γ (eqAt w p y z) 512) :
    Pf Γ (eqAt w p x z) (T+6) :=
  pad (ap (ap (ap (a.here.trans p x y z) vp) h) t) (by decide)

/-- Only the first inclusion is used, at a composed lower edge. -/
theorem includeChild (a : Data Γ w)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (h : Pf Γ (eqAt w p x y) 512)
    (c : Pf Γ (Atoms.EqLogic.active w q z x) 512) :
    Pf Γ (memAt w q z y) (max T d + 7) := by
  have g := (Atoms.EqLogic.split a.expand vp h).1
  have mb : price (Atoms.EqLogic.included w p x y) ≤ K :=
    Atoms.Mem.cap (Atoms.EqLogic.inclDepth _ _ _ _) (by decide)
  have one := (g.allE q).enlarge (max_le le_rfl mb) le_rfl
  rw [rename,rename,Atoms.EqLogic.renChildren] at one
  have j := ap (ap one vq) qp
  have sb : price (Atoms.EqLogic.children w q x y) ≤ K :=
    Atoms.Mem.cap (Atoms.EqLogic.childDepth _ _ _ _) (by decide)
  have two := (j.allE z).enlarge (max_le le_rfl sb) le_rfl
  rw [rename,renMem] at two
  exact pad (ap two c) (by unfold T Atoms.EqLogic.H; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
