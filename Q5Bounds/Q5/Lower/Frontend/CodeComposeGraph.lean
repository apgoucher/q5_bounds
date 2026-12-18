import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

/-! # Opening a hierarchy computation at its graph nodes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def powers (u v : Fin n) :=
  HF.Formula.all ((sub 0 v.succ).imp (.mem 0 u.succ))

def covers (g t u : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (powers u.succ 0))

def subsetAt (g t x : Fin n) :=
  ex (andF (entry g.succ t.succ 0) (sub x.succ 0))

def reason (g s x : Fin n) :=
  ex (andF (.mem 0 s.succ) (subsetAt g.succ 0 x.succ))

def node (g s u : Fin n) :=
  andF (.all (.imp (.mem 0 u.succ) (reason g.succ s.succ 0)))
    (.all (.imp (.mem 0 s.succ) (covers g.succ 0 u.succ)))

def good (g : Fin n) :=
  HF.Formula.all (.all ((entry g.succ.succ 1 0).imp (node g.succ.succ 1 0)))

def record (g s u : Fin n) := andF (good g) (entry g s u)

theorem renSub (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (sub s u) = sub (σ s) (σ u) := rfl

theorem renGood (σ : Fin n → Fin m) (g : Fin n) :
    rename σ (good g) = good (σ g) := rfl

theorem renNode (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (node g s u) = node (σ g) (σ s) (σ u) := rfl

theorem renEntry (σ : Fin n → Fin m) (g s u : Fin n) :
    rename σ (entry g s u) = entry (σ g) (σ s) (σ u) := rfl

theorem levelEq (s u : Fin n) : level s u = ex (record 0 s.succ u.succ) := by
  rw [level,GraphKit.levelFormula,GraphKit.computation,Line.rename_comp,
    SetArithmetic.two_map,Q5Bounds.Theory.StructuralRecursion.template,Line.rename_ex,
    Line.rename_and,renEntry]
  rfl

theorem Hit.graph (h : Hit Γ (level s u) d) :
    Hit Γ (ex (record 0 s.succ u.succ)) d := by
  rw [← levelEq]
  exact h

theorem levelOf (h : Hit Γ (good g) d) (a : Pf Γ (entry g s u) e) :
    Pf Γ (level s u) (max d e+36) := by
  have w : Goal Γ (ex (record 0 s.succ u.succ)) (max d e+36) := by
    apply Goal.witness (P:=record 0 s.succ u.succ) g
    rw [record,Line.rename_and,renGood,renEntry]
    exact (done h.pf).leftRight (done a)
  rw [←levelEq] at w
  exact w (small (levelDepth ..))

theorem Hit.rowAt (h : Hit Γ (good g) d) (a : Pf Γ (entry g s u) e) :
    Hit Γ (node g s u) (max (d+4) e+1) := by
  have b := h.atSlot s
  rw [rename,rename,renEntry,renNode] at b
  have c := b.atSlot u
  rw [rename,renEntry,renNode] at c
  exact c.ap a

theorem Hit.cover (h : Hit Γ (node g s u) d) (a : Pf Γ (.mem t s) e) :
    Hit Γ (covers g t u) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem t s).imp (covers g t u)) (d+26) := h.right.atSlot t
  exact b.ap a

theorem Hit.justify (h : Hit Γ (node g s u) d) (a : Pf Γ (.mem x u) e) :
    Hit Γ (reason g s x) (max (d+26) e+1) := by
  have b : Hit Γ ((HF.Formula.mem x u).imp (reason g s x)) (d+26) := h.left.atSlot x
  exact b.ap a

theorem levelBelow (h : Pf Γ (level s u) d) (a : Pf Γ (.mem t s) e) :
    Pf Γ (ex (level t.succ 0)) (max d e+224) := by
  have w := (Hit.mk h (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) a)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have l : depth (ex (level t.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have m := levelDepth t.succ 0
    omega
  apply pad (d:=max d (e+176)+48) _ (by omega)
  refine w.elim (e:=e+176) ?_ l
  rw [Line.rename_ex,renLevel]
  apply Goal.raise (d:=max (max 55 e+1) 72+48) _ (by omega)
  refine c.elim (e:=72) ?_
  rw [Line.rename_ex,renLevel]
  apply Goal.witness (P:=level t.succ.succ.succ 0) 0
  rw [renLevel]
  exact done k

end Q5Bounds.Frontend.SetProof.Order.Compose
end
