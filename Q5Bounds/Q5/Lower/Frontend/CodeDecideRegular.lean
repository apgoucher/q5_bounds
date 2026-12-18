import Q5Bounds.Q5.Lower.Frontend.CodeDecideStep

/-! # Atomic regularity and denial at low height -/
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

variable {r : Nat} {σ : Fin r → Fin n} {u : HF.Formula r}

/-- A denial is impossible at any condition that has a refinement forcing the atom. -/
theorem contradict (sm : depth u ≤ 1000) (v : Pf Γ (valid w q) 512)
    (l : Pf Γ (edge w q p) d) (no : Pf Γ (tr w p σ (N u)) 512)
    (h : Pf Γ (tr w q σ u) e) :
    Pf Γ .bot (max (max d e) 512+5) := by
  have cap : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have step := Force.mp (a:=u) (b:=.bot) (e:=max (max d e) 512) cap no
    (pad v (by omega)) (pad l (by omega)) (pad h (by omega))
  exact pad step (by omega)

theorem regular (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (atU : Atom u) (sm : depth u ≤ 1000)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (tr (w.map f) q (f ∘ σ) (N u)) 512 →
        Pf Δ .bot d) :
    Pf Γ (tr w p σ u) (max d T+16) := by
  have cap : depth (N (N u)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have nn := belowI (w:=w) (p:=p) (Γ:=Γ) (σ:=σ) (a:=N u) (b:=.bot) (d:=d) cap bad
  exact pad (ap (ap ((Laws.here A.order).regular atU p σ) v) nn) (by unfold T; omega)

def notMem (w : Site n) (p b x : Fin n) := tr w p (two b x) (N (.mem 0 1))
def notEq (w : Site n) (p b x : Fin n) := tr w p (two b x) (N (.eq 0 1))
def either (w : Site n) (p b x : Fin n) := tr w p (two b x) (orF (.mem 0 1) (.eq 0 1))

theorem carryNotMem (i : Force.extend f Γ Δ) (h : Pf Γ (notMem w p x y) d) :
    Pf Δ (notMem (w.map f) (f p) (f x) (f y)) d := by
  have a := carryTr i h
  rw [SetArithmetic.two_map] at a
  exact a

theorem carryNotEq (i : Force.extend f Γ Δ) (h : Pf Γ (notEq w p x y) d) :
    Pf Δ (notEq (w.map f) (f p) (f x) (f y)) d := by
  have a := carryTr i h
  rw [SetArithmetic.two_map] at a
  exact a

theorem denyMem (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) d)
    (no : Pf Γ (notMem w p x y) 512) (h : Pf Γ (memAt w q x y) e) :
    Pf Γ .bot (max (max d e) 512+5) :=
  contradict (σ:=two x y) (u:=.mem 0 1) (by decide) v l no h

theorem denyEq (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) d)
    (no : Pf Γ (notEq w p x y) 512) (h : Pf Γ (eqAt w q x y) e) :
    Pf Γ .bot (max (max d e) 512+5) :=
  contradict (σ:=two x y) (u:=.eq 0 1) (by decide) v l no h

end Q5Bounds.Frontend.SetProof.Decide
end
