import Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

/-! # Opening a forced membership test

Membership requires a witness below every stronger condition. Only
the condition of the witness matters to order reasoning, so the
child and its equality certificate stay together in a single formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Mem
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open Atomic (five)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf Site valid edge tr N K get pad ap extend carry carryValid carryEdge carryTr)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q s x y : Fin n}

open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Q5Bounds.Choice.SetForcing.Certificate.equalF
  from Q5Bounds.Choice.AtomicConstruction
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

abbrev V := 2^238

def mem (w : Site n) (p x y : Fin n) := tr w p (two x y) (.mem 0 1)

def link (w : Site n) (q p : Fin n) := andF (valid w q) (edge w q p)

def point : HF.Formula 5 :=
  ex (andF (Certificate.activeF 1 0 3 4 5) (Q5Bounds.Choice.SetForcing.Certificate.equalF 1 2 0 4 5))

def hit (w : Site n) (s x y : Fin n) :=
  rename (five s x y w.carrier w.order) point

def sample (w : Site n) (q x y : Fin n) :=
  andF (link (w.map Fin.succ) 0 q.succ) (hit (w.map Fin.succ) 0 x.succ y.succ)

def found (w : Site n) (q x y : Fin n) := ex (sample w q x y)

theorem memEq (w : Site n) (p x y : Fin n) :
    mem w p x y = .all (.imp (link (w.map Fin.succ) 0 p.succ)
      (found (w.map Fin.succ) 0 x.succ y.succ)) := rfl

theorem moveLink (f : Fin n → Fin m) :
    rename f (link w q p) = link (w.map f) (f q) (f p) := rfl

theorem moveHit (f : Fin n → Fin m) :
    rename f (hit w s x y) = hit (w.map f) (f s) (f x) (f y) := by
  rw [hit,Line.rename_comp,Atomic.mapFive]
  rfl

theorem moveFound (f : Fin n → Fin m) :
    rename f (found w q x y) = found (w.map f) (f q) (f x) (f y) := by
  rw [found,Line.rename_ex,sample,Line.rename_and,moveLink,moveHit]
  rfl

theorem validDepth (w : Site n) (q : Fin n) : depth (valid w q) ≤ 10 := Nat.zero_le _

theorem edgeDepth (w : Site n) (q p : Fin n) : depth (edge w q p) ≤ 86 := by
  have e := depth_rename (SetArithmetic.three w.order q p) (entry 0 1 2)
  exact e.le.trans (by decide +kernel)

theorem linkDepth (w : Site n) (q p : Fin n) : depth (link w q p) ≤ 90 := by
  rw [link,depth_and]
  have a := validDepth w q
  have b := edgeDepth w q p
  omega

theorem sampleDepth (w : Site n) (q x y : Fin n) : depth (sample w q x y) ≤ 256 := by
  rw [sample,depth_and,hit,depth_rename]
  have a := linkDepth (w.map Fin.succ) 0 q.succ
  have b : depth point ≤ 240 := by decide +kernel
  omega

theorem foundDepth (w : Site n) (q x y : Fin n) : depth (found w q x y) ≤ 260 := by
  rw [found,depth_ex]
  have a := sampleDepth w q x y
  omega

theorem memDepth (w : Site n) (p x y : Fin n) : depth (mem w p x y) ≤ 86 :=
  (Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p w.carrier w.order w.names
    (two x y)).trans (by decide)

theorem cheap {a : HF.Formula n} {r : Nat} (h : depth a ≤ r) (hr : r ≤ 1024) :
    price a + 64 ≤ K := by
  unfold price K
  omega

theorem cap {a : HF.Formula n} {r : Nat} (h : depth a ≤ r) (hr : r ≤ 1024) :
    price a ≤ K := (Nat.le_add_right _ 64).trans (cheap h hr)

theorem introMem
    (b : Pf (link (w.map Fin.succ) 0 p.succ :: Γ.map (rename Fin.succ))
      (found (w.map Fin.succ) 0 x.succ y.succ) d) :
    Pf Γ (mem w p x y) (d+6) := by
  have h := cap (memDepth w p x y) (by decide)
  rw [memEq] at h ⊢
  apply b.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h ⊢
  omega

theorem useMem (a : Pf Γ (mem w p x y) d) (l : Pf Γ (link w q p) e) :
    Pf Γ (found w q x y) (max d e+3) := by
  have h := cap (memDepth w p x y) (by decide)
  rw [memEq] at h a
  have t := a.allE q
  rw [rename,moveLink,moveFound] at t
  exact (t.mp l).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
