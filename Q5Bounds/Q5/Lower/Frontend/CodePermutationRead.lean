import Q5Bounds.Q5.Lower.Frontend.CodePermutationBase
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase

/-! # Opening a graph entry at its actual endpoints -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)

theorem orderedDepth (a b z : Fin n) : depth (ordered a b z) = 19 := rfl
theorem doubleDepth (a b z : Fin n) : depth (doubleton a b z) = 7 := rfl
theorem entryDepth (a b z : Fin n) : depth (entry a b z) = 24 := rfl
theorem rowDepth (w τ i y a : Fin n) : depth (rowF w τ i y a) = 31 := by
  simp only [rowF,depth_ex,depth_and,orderedDepth]; rfl

theorem depMember (t : Target) (G T v w : Fin n) :
    depth (member t G T v w) ≤ 200 := by
  cases t <;> simp only [member,conditionMember,nameMember,Switch.orDepth,
    rowMatch,nameMatch,label,isRow,depth_and,depth_ex,rowDepth,orderedDepth,doubleDepth,
    entryDepth,Switch.swapDepth,depth] <;> decide

theorem renMember (f : Fin n → Fin m) :
    rename f (member t G T v w) = member t (f G) (f T) (f v) (f w) := by cases t <;> rfl

theorem renCovers (f : Fin n → Fin m) :
    rename f (covers t G T x y) = covers t (f G) (f T) (f x) (f y) := by
  simp only [covers,Line.rename_and,rename,Line.rename_ex,renMember]; rfl

theorem depCovers (t : Target) (G T x y : Fin n) :
    depth (covers t G T x y) ≤ 220 := by
  have l := depMember t G.succ.succ T.succ.succ 1 0
  have r := depMember t G.succ.succ T.succ.succ 0 1
  simp only [covers,depth_and,depth,depth_ex]; omega

def report (t : Target) (G M T x y : Fin n) :=
  andF (.mem x M) (andF (.mem y M) (covers t G T x y))

theorem reportSmall (t : Target) (G M T x y : Fin n) :
    depth (report t G M T x y) ≤ 230 := by
  have s := depCovers t G T x y
  simp only [report,depth_and,depth]; omega

theorem renReport (f : Fin n → Fin m) :
    rename f (report t G M T x y) = report t (f G) (f M) (f T) (f x) (f y) := by
  simp only [report,Line.rename_and,renCovers]; rfl

theorem depEnds (t : Target) (G M T z a b : Fin n) :
    depth (ends t G M T z a b) ≤ 240 := by
  change depth (andF (ordered a b z) (report t G M T a b)) ≤ 240
  have p : depth (ordered a b z) = 19 := rfl
  have s := reportSmall t G M T a b
  rw [depth_and]; omega

open Order.Compose (Hit)

private theorem recoverEnds (E : EqEnv Γ)
    (u : Pf Γ (ordered x y z) 24) (v' : Pf Γ (ends t G M T z a b) 0) :
    Pf Γ (report t G M T x y) 13000 := by
  have s : price (ends t G M T z a b) ≤ K := by
    have := depEnds t G M T z a b
    unfold price K; omega
  obtain ⟨l,r⟩ := pairInj E (v'.left s) u
  let F := report t (2:Fin 5) 3 4 0 1
  have z' := changeTwo E F ((reportSmall ..).trans (by decide)) (three G M T) l r (e:=24)
  unfold F at z'
  rw [renReport,renReport] at z'
  exact pad (z' (v'.right s)) (by decide)

private theorem getEnds (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Pf Γ (ordered x y z) 24) (m : Pf Γ (.mem z G) 24) :
    Pf Γ (report t G M T x y) 13100 := by
  have s := depEnds t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0
  have a : Hit Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) 26 := by
    refine ⟨graphAt h z,?_⟩
    simp only [iffF,admits,depth_ex,depth_and,depth]; omega
  have p := (a.left.ap m).right
  apply pad (openPair (e:=13000) (Q:=report t G M T x y) p.pf (s.trans (by decide))
    ((reportSmall ..).trans (by decide)) ?_) (by decide)
  intro Θ i v'
  rw [renReport]
  exact recoverEnds (E.map i) (z:=z.succ.succ) (a:=1) (b:=0) (carry i u) v'

theorem readEntry (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0) (r : Pf Γ (entry G x y) 512) :
    Pf Γ (report t G M T x y) 13200 := by
  apply pad (openAt (e:=13100) (Q:=report t G M T x y) r (of_decide_eq_true rfl)
    ((reportSmall ..).trans (by decide)) ?_) (by decide)
  intro Θ i w'
  rw [renReport]
  exact getEnds (E.map i) (carryGraph i h) (z:=0)
    (w'.left (of_decide_eq_true rfl)) (w'.right (of_decide_eq_true rfl))

theorem readCovers (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0) (r : Pf Γ (entry G x y) 512) :
    Pf Γ (covers t G T x y) 13248 := by
  have p := Hit.mk (readEntry E h r) ((reportSmall ..).trans (by decide))
  exact p.right.right.pf

theorem forward (c : Pf Γ (covers t G T x y) 13248) (u : Pf Γ (.mem v x) 512) :
    Pf Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0))) 13275 := by
  have b := Hit.mk c ((depCovers ..).trans (by decide))
  have a := (b.left.atSlot v).pf
  simp only [rename,Line.rename_ex,Line.rename_and,renMember] at a
  exact ap a u

theorem backward (c : Pf Γ (covers t G T x y) 13248) (u : Pf Γ (.mem w y) 512) :
    Pf Γ (ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))) 13275 := by
  have b := Hit.mk c ((depCovers ..).trans (by decide))
  have a := (b.right.atSlot w).pf
  simp only [rename,Line.rename_ex,Line.rename_and,renMember] at a
  exact ap a u
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
