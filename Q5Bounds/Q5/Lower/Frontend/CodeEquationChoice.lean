import Q5Bounds.Q5.Lower.Frontend.CodeEquationForward

/-! # Totalising a relation before applying Collection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- If a witness exists, the supplied value must witness the relation. -/
def conditional (b : HF.Formula (n+1)) := (rename Fin.succ (ex b)).imp b

private theorem forbid (b : HF.Formula (n+1)) (hb : depth b ≤ 100) :
    Pf ((ex (conditional b)).imp .bot :: Γ) ((ex b).imp .bot) 65 := by
  let goal := ex (conditional b)
  let Δ := ex b :: goal.imp .bot :: Γ
  let Λ := b :: Δ.map (rename Fin.succ)
  have h : Pf (rename Fin.succ (ex b) :: Λ) b 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Λ (conditional b) 2 := by
    apply h.impI.enlarge _ le_rfl
    simp only [K,price,depth,depth_ex,depth_rename]; omega
  have c : price (ex (conditional b)) ≤ K := by
    simp only [K,price,conditional,depth,depth_ex,depth_rename]; omega
  have no : Pf Λ ((rename Fin.succ goal).imp .bot) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Δ (ex b) 0 := get List.mem_cons_self
  have clash : Pf Λ (rename Fin.succ .bot) 15 := ap no (r.exFresh c)
  have t := a.exE (q:=.bot) clash (by simp only [K,price,depth_ex]; omega) (of_decide_eq_true rfl)
  apply t.impI.enlarge _ le_rfl
  simp only [K,price,depth,depth_ex]; omega

private theorem vacuous (b : HF.Formula (n+1)) (hb : depth b ≤ 100) (t : Fin n) :
    Pf ((ex (conditional b)).imp .bot :: Γ) (ex (conditional b)) 90 := by
  let Δ := (ex (conditional b)).imp .bot :: Γ
  let Θ := ex b :: Δ
  have a : Pf Θ (ex b) 0 := get List.mem_cons_self
  have bad := ap ((forbid (Γ:=Γ) b hb).weaken (Θ:=Θ) fun _ i => .tail _ i) a
  have c : Pf Θ (rename (atSlot t) b) 76 := by
    apply ((bad.weaken (Θ:=(rename (atSlot t) b).imp .bot :: Θ)
      fun _ i => .tail _ i).impI.classical).enlarge _ le_rfl
    simp only [price,depth,depth_rename,K]; omega
  apply Deriv.exI t
  · rw [conditional,rename,Line.rename_comp,show atSlot t ∘ Fin.succ = id from rfl,renameId]
    apply c.impI.enlarge _ le_rfl
    simp only [price,depth,depth_ex,depth_rename,K]; omega
  · simp only [price,conditional,depth_ex,depth,depth_rename,K]; omega

theorem totalise (Γ : List (HF.Formula n)) (b : HF.Formula (n+1))
    (hb : depth b ≤ 100) (t : Fin n) : Pf Γ (ex (conditional b)) 101 := by
  let Δ := (ex (conditional b)).imp .bot :: Γ
  have no : Pf Δ ((ex (conditional b)).imp .bot) 0 := get List.mem_cons_self
  apply (ap no (vacuous b hb t)).impI.classical.enlarge _ le_rfl
  simp only [K,price,conditional,depth_ex,depth,depth_rename]; omega

/-- Domain restriction and collection bounds are expressed in the
membership language. The two innermost slots are output, input. -/
def allIn (A : Fin n) (b : HF.Formula (n+1)) := HF.Formula.all (.imp (.mem 0 A.succ) b)
def forEach (A B : Fin n) (b : HF.Formula (n+2)) :=
  allIn A (ex (andF (.mem 0 B.succ.succ) b))

def cell (w : Site n) (s u : Fin n) : HF.Formula (n+2) :=
  conditional (cert (w.map (Fin.succ ∘ Fin.succ)) 0 s.succ.succ u.succ.succ 1)

def row (w : Site n) (D s u W : Fin n) : HF.Formula n := forEach D W (cell w s u)
def block (w : Site n) (D s U : Fin n) : HF.Formula n :=
  forEach D U (row (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ s.succ.succ 1 0)
def table (w : Site n) (D L : Fin n) : HF.Formula n :=
  forEach w.carrier L (block (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0)

def rows (w : Site n) (D s u : Fin n) :=
  ex (row (w.map Fin.succ) D.succ s.succ u.succ 0)
def blocks (w : Site n) (D s : Fin n) :=
  ex (block (w.map Fin.succ) D.succ s.succ 0)
def tables (w : Site n) (D : Fin n) :=
  ex (table (w.map Fin.succ) D.succ 0)

def collectV (w : Site n) (D s u : Fin n) :=
  (allIn D (ex (cell w s u))).imp (rows w D s u)

def collectU (w : Site n) (D s : Fin n) :=
  (allIn D (rows (w.map Fin.succ) D.succ s.succ 0)).imp (blocks w D s)

def collectS (w : Site n) (D : Fin n) :=
  (allIn w.carrier (blocks (w.map Fin.succ) D.succ 0)).imp (tables w D)

def fresh (Γ : List (HF.Formula n)) := Γ.map (rename Fin.succ)

structure Collection (Γ : List (HF.Formula n)) (w : Site n) (D : Fin n) : Prop where
  atV : Pf (fresh (fresh Γ))
    (collectV (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0) 10
  atU : Pf (fresh Γ) (collectU (w.map Fin.succ) D.succ 0) 10
  atS : Pf Γ (collectS w D) 10

theorem forEachDepth (a b : Fin n) (u : HF.Formula (n+2)) :
    depth (forEach a b u) = depth u + 8 := by
  simp only [forEach,allIn,depth,depth_ex,depth_and,Nat.zero_max]

theorem cellDepth (w : Site n) (s u : Fin n) : depth (cell w s u) ≤ 73 := by
  have k := certDepth (w.map (Fin.succ ∘ Fin.succ)) 0 s.succ.succ u.succ.succ 1
  simp only [cell,conditional,depth,depth_rename,depth_ex]; omega

theorem rowDepth (w : Site n) (D s u W : Fin n) : depth (row w D s u W) ≤ 81 := by
  rw [row,forEachDepth]; exact Nat.add_le_add_right (cellDepth ..) 8

theorem blockDepth (w : Site n) (D s U : Fin n) : depth (block w D s U) ≤ 89 := by
  rw [block,forEachDepth]; exact Nat.add_le_add_right (rowDepth ..) 8

theorem tableDepth (w : Site n) (D L : Fin n) : depth (table w D L) ≤ 97 := by
  rw [table,forEachDepth]; exact Nat.add_le_add_right (blockDepth ..) 8

theorem tablesDepth (w : Site n) (D : Fin n) : depth (tables w D) ≤ 100 := by
  rw [tables,depth_ex]; exact Nat.add_le_add_right (tableDepth ..) 3

private theorem total {b : HF.Formula (n+1)} (A : Fin n)
    (h : Pf (fresh Γ) b d) (r : depth b ≤ 100) : Pf Γ (allIn A b) (d+6) := by
  apply (h.weaken (Θ:=HF.Formula.mem 0 A.succ :: fresh Γ)
    fun _ i => .tail _ i).impI.allI.enlarge _ le_rfl
  simp only [K,price,depth]; omega

theorem collect {D : Fin n} (c : Collection Γ w D) : Pf Γ (tables w D) 122 := by
  let w₁ := w.map Fin.succ
  let w₂ := w.map (Fin.succ ∘ Fin.succ)
  have a : Pf (fresh (fresh (fresh Γ))) (ex (cell w₂ 1 0)) 101 :=
    totalise _ _ ((certDepth ..).trans (by decide)) 0
  have ra : depth (ex (cell w₂ 1 0)) ≤ 100 := by
    rw [depth_ex]; exact (Nat.add_le_add_right (cellDepth ..) 3).trans (by decide)
  have b : Pf (fresh (fresh Γ)) (rows w₂ D.succ.succ 1 0) 108 :=
    ap c.atV (total D.succ.succ a ra)
  have rb : depth (rows w₂ D.succ.succ 1 0) ≤ 100 := by
    rw [rows,depth_ex]; exact (Nat.add_le_add_right (rowDepth ..) 3).trans (by decide)
  have t : Pf (fresh Γ) (blocks w₁ D.succ 0) 115 := ap c.atU (total D.succ b rb)
  have rt : depth (blocks w₁ D.succ 0) ≤ 100 := by
    rw [blocks,depth_ex]; exact (Nat.add_le_add_right (blockDepth ..) 3).trans (by decide)
  exact ap c.atS (total w.carrier t rt)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
