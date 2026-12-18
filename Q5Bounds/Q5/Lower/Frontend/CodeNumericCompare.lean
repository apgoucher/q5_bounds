import Q5Bounds.Q5.Lower.Frontend.CodeNumericLogic
import Q5Bounds.Q5.Lower.Frontend.CodeNumericNames

/-! # Uniqueness of the forced empty set and of a forced successor -/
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

abbrev Fh : Nat := H + 500000

variable {r : Nat} {σ : Fin r → Fin n}

/-- The first argument of the matrix is the chosen witness. -/
def Determines (P : HF.Formula (r+1)) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n} (σ : Fin r → Fin n),
    Foundation.Data Γ w → Pf Γ (valid w p) 512 →
    Pf Γ (tr w p (Fin.cases x σ) P) Fh → Pf Γ (tr w p (Fin.cases y σ) P) Fh →
    InclusionTest Γ w p x y

theorem emptyDetermines : Determines (empty (0 : Fin 3)) := by
  intro n Γ w p x y σ A v hx _ m Δ f i q b vq l live mem
  have law := Force.allE (u:=N (.mem 0 (Fin.succ 0))) (by decide +kernel)
    (carryTr i hx) live
  have bad := Force.mp (a:=.mem 0 (Fin.succ 0)) (b:=.bot) (by decide +kernel)
    law (e:=H) (pad vq (by decide)) (pad l (by decide)) mem
  apply pad (regular (u:=.mem 0 1) (σ:=two b (f y)) (A.map i) vq
    (.mem 0 1) (by decide) (d:=Fh+10) ?_) (by decide)
  intro _ _ _ j _ _ _ _
  exact pad (carry j bad) (by decide)

private def atom : HF.Formula 5 := .mem 0 1
private def casesF : HF.Formula 5 := orF (.mem 0 2) (.eq 0 2)
private def equivF := andF (atom.imp casesF) (casesF.imp atom)

private theorem equivAt (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (tr w p σ (successor 1 0)) Fh)
    (i : Force.extend f Γ Δ) (q b : Fin m)
    (vq : Pf Δ (valid (w.map f) q) 512) (l : Pf Δ (edge (w.map f) q (f p)) 512)
    (live : Pf Δ (named (w.map f) b) H) :
    Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ σ)) equivF) (Fh+5000) := by
  have u : Pf Γ (tr w p σ (.all equivF)) Fh := h
  have a := Force.allE (u:=equivF) (by decide +kernel) (carryTr i u) live
  have d := down (A.map i).order (a:=equivF) (by decide +kernel)
    (pad (carryValid i v) (by decide)) (pad vq (by decide)) (pad l (by decide)) a
  exact pad d (by decide +kernel)

private theorem readAtom (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ atom = memAt w p (σ 0) (σ 1) := rfl

private theorem readCases (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ casesF = either w p (σ 0) (σ 2) := by
  have r : casesF = rename (two 0 2) (orF (.mem 0 1) (.eq 0 1)) := rfl
  rw [r,tr,Line.Ground.translateRename,SetArithmetic.two_map]; rfl

attribute [local irreducible] Force.tr
set_option maxHeartbeats 65000 in
theorem successorDetermines : Determines (successor (1 : Fin 4) 0) := by
  intro n Γ w p x y σ A v hx hy m Δ f i q b vq l live mem
  have L : Laws Δ (w.map f) := (A.map i).order
  have toCases := firstAt (P:=atom.imp casesF) (Q:=casesF.imp atom)
    L vq (by decide +kernel) (by decide +kernel)
    (equivAt (Fin.cases x σ) A v hx i q b vq l live)
  have fromCases := secondAt (P:=atom.imp casesF) (Q:=casesF.imp atom)
    L vq (by decide +kernel) (by decide +kernel)
    (equivAt (Fin.cases y σ) A v hy i q b vq l live)
  have r := self L (pad vq (by decide))
  have input : Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ Fin.cases x σ)) atom) H := by
    rw [readAtom]
    exact mem
  have s := Force.mp (σ:=Fin.cases b (f ∘ Fin.cases x σ)) (a:=atom) (b:=casesF) (by decide +kernel) toCases (e:=H)
    (pad vq (by decide)) (pad r (by decide)) input
  rw [readCases] at s
  have s' : Pf Δ (tr (w.map f) q (Fin.cases b (f ∘ Fin.cases y σ)) casesF)
      (Fh+110000) := by
    rw [readCases]
    exact pad s (by decide)
  have u := Force.mp (σ:=Fin.cases b (f ∘ Fin.cases y σ)) (a:=casesF) (b:=atom) (by decide +kernel) fromCases
    (e:=Fh+110000) (pad vq (by decide)) (pad r (by decide)) s'
  rw [readAtom] at u
  exact pad u (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
