import Q5Bounds.Q5.Lower.Frontend.CodeComposeRank

/-! # Reading the child contribution to a rank computation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

def step (x w : Fin n) := orF (.mem x w) (.eq x w)
def into (u v : Fin n) :=
  HF.Formula.all ((step 0 v.succ).imp (.mem 0 u.succ))

def has (g t u : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (into u.succ 0))

def fromChild (g t x : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (step x.succ 0))

def via (g s x : Fin n) :=
  ex (andF (.mem 0 s.succ) (fromChild g.succ 0 x.succ))

def row (g s u : Fin n) :=
  andF (.all (.imp (.mem 0 u.succ) (via g.succ s.succ 0)))
    (.all (.imp (.mem 0 s.succ) (has g.succ 0 u.succ)))

def valid (g : Fin n) :=
  HF.Formula.all (.all ((entry g.succ.succ 1 0).imp (row g.succ.succ 1 0)))

def trace (g s u : Fin n) := andF (valid g) (entry g s u)

theorem renValid (σ : Fin n → Fin m) (g : Fin n) :
    rename σ (valid g) = valid (σ g) := rfl

theorem renRow (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (row g s u) = row (σ g) (σ s) (σ u) := rfl

theorem rankEq (s u : Fin n) : rank s u = ex (trace 0 s.succ u.succ) := by
  rw [rank,binary,GraphKit.rankFormula,GraphKit.computation,Line.rename_comp,
    SetArithmetic.two_map,Q5Bounds.Theory.StructuralRecursion.template,Line.rename_ex,
    Line.rename_and,renEntry]
  rfl

theorem read (h : Hit Γ (rank s u) d) :
    Hit Γ (ex (trace 0 s.succ u.succ)) d := by
  rw [← rankEq]
  exact h

theorem output (h : Hit Γ (valid g) d) (a : Pf Γ (entry g s u) e) :
    Pf Γ (rank s u) (max d e+36) := by
  have w : Goal Γ (ex (trace 0 s.succ u.succ)) (max d e+36) := by
    apply Goal.witness (P:=trace 0 s.succ u.succ) g
    rw [trace,Line.rename_and,renValid,renEntry]
    exact (done h.pf).leftRight (done a)
  rw [←rankEq] at w
  exact w (small (rankSize ..))

theorem atEntry (h : Hit Γ (valid g) d) (a : Pf Γ (entry g s u) e) :
    Hit Γ (row g s u) (max (d+4) e+1) := by
  have b := h.atSlot s
  rw [rename,rename,renEntry,renRow] at b
  have c := b.atSlot u
  rw [rename,renEntry,renRow] at c
  exact c.ap a

theorem child (h : Hit Γ (row g s u) d) (a : Pf Γ (.mem t s) e) :
    Hit Γ (has g t u) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem t s).imp (has g t u)) (d+26) := h.right.atSlot t
  exact b.ap a

theorem explain (h : Hit Γ (row g s u) d) (a : Pf Γ (.mem x u) e) :
    Hit Γ (via g s x) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem x u).imp (via g s x)) (d+26) := h.left.atSlot x
  exact b.ap a

theorem included (eq : EqEnv Γ) (h : Hit Γ (into u w) 24) : Pf Γ (.mem w u) 27 := by
  have p : Hit Γ ((step w w).imp (.mem w u)) 26 := h.atSlot w
  have b : Goal Γ (step w w) 4 :=
    (done (Order.extra ((HF.Formula.mem w w).imp .bot) (eq.refl w))).imp
  exact (p.ap (b (of_decide_eq_true rfl))).pf

theorem lower (eq : EqEnv Γ) (a : Pf Γ (rank s u) 0) (b : Pf Γ (.mem t s) 0) :
    Pf Γ (gain t u) 256 := by
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := child (atEntry B.left B.right.pf) (t:=t.succ) (Force.carry (added P Γ) b)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (into u.succ.succ 0)
  have G := B.left.push D
  rw [renValid] at G
  have k := output G C.opened.left.pf
  have m := included ((eq.next P).next D) C.opened.right
  have sz : depth (gain t u) ≤ 430 := by
    rw [gain,depth_ex,depth_and,depth]; have := rankSize t.succ 0; omega
  refine pad (A.elim (e:=160) ?_ sz) (by decide)
  rw [gain,Line.rename_ex,Line.rename_and,renRank,rename]
  refine Goal.raise (C.elim (e:=96) ?_) (by decide)
  rw [Line.rename_ex,Line.rename_and,renRank,rename]
  refine Goal.witness (P:=andF (rank t.succ.succ.succ 0) (.mem 0 u.succ.succ.succ)) 0 ?_
  rw [Line.rename_and,renRank,rename]
  exact (done k).leftRight (done m)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
