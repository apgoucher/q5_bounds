import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistry

/-! # The binary move clause and the one-parameter reflection clause

Instantiate the tuple binders in reverse order. For example the first
two slots of the move conclusion are filled by y and b after x and u
have supplied the corresponding source tuple.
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
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open private Clause.keep Clause.slot Clause.moveLaw Clause.reflectLaw
  from Q5Bounds.Q5.Lower.GraphClauses
open Force (get ap)

def binary (P : HF.Formula 2) (x u : Fin n) := rename (two x u) P

theorem renBinary (P : HF.Formula 2) (f : Fin n → Fin m) (x u : Fin n) :
    rename f (binary P x u) = binary P (f x) (f u) := by
  rw [binary,Line.rename_comp,SetArithmetic.two_map]
  rfl

def bothWays (P : HF.Formula 2) (x u y v : Fin n) :=
  andF ((binary P x u).imp (binary P y v)) ((binary P y v).imp (binary P x u))

def ready (P : HF.Formula 2) (e x u : Fin n) := andF (image e x) (binary P x u)

def emptyTail : HF.Formula n := .imp .bot .bot

theorem emptyProof (Γ : List (HF.Formula n)) : Pf Γ emptyTail 2 := by
  have t : Pf (HF.Formula.bot :: Γ) .bot 0 := get List.mem_cons_self
  exact t.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem moveExact (P : HF.Formula 2) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.imp (andF (entry 4 2 0) (andF (entry 4 3 1) emptyTail))
        (bothWays P 2 3 0 1))))) := by
  have a : Clause.keep (k:=3) 2 ∘ Clause.slot (k:=1) 2 = two (2 : Fin 5) 3 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have b : Clause.slot (k:=3) 2 = two (0 : Fin 5) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.moveLaw,a,b]
  rfl

private theorem reflectExact (P : HF.Formula 2) :
    Clause.law (.reflect P) =
      .all (.imp (andF (image 1 0) emptyTail)
        (.imp (ex (binary P 0 1)) (ex (ready P 2 0 1)))) := by
  have a : Fin.cases (0 : Fin 3) (Fin.succ ∘ Clause.slot (k:=1) 1) = two (0 : Fin 3) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.reflectLaw,a]
  rfl

private theorem capacity {w : HF.Formula n} (s : depth w ≤ 700) : price w ≤ K := by
  unfold K price
  omega

private theorem ent (e x y : Fin n) : depth (entry e x y) = 24 := rfl
private theorem roomMove (sm : depth P ≤ 470) :
    depth (Clause.law (.move P)) ≤ 520 :=
  (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*2)) 40)

theorem Registry.applyTwo (g : Registry Γ e) (m : Clause.move P ∈ tests.clauses)
    (sm : depth P ≤ 470) (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h) :
    Pf Γ (bothWays P x u y v) (max 560 (h+48)+1) := by
  have s := roomMove sm
  have a := g.read _ m
  rw [registered,moveExact] at a
  rw [moveExact] at s
  have b := a.specialise u (capacity (s.trans (by decide)))
  have c := b.specialise x (capacity (by simp only [depth] at s ⊢; omega))
  have d := c.specialise v (capacity (by simp only [depth] at s ⊢; omega))
  have t := d.specialise y (capacity (by simp only [depth] at s ⊢; omega))
  simp only [bothWays,Line.rename_and,rename,renBinary] at t
  have law : Pf Γ ((andF (entry e x y) (andF (entry e u v) emptyTail)).imp
      (bothWays P x u y v)) 560 := t
  have tail := uv.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have inp := xy.andI tail (of_decide_eq_true rfl)
  have endPf := Force.ap law inp
  exact Force.pad endPf (by omega)

theorem Registry.send (g : Registry Γ e) (m : Clause.move P ∈ tests.clauses)
    (sm : depth P ≤ 470) (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h)
    (hx : Pf Γ (binary P x u) h) : Pf Γ (binary P y v) (max 560 h + 74) := by
  have k := g.applyTwo m sm xy uv
  have p := k.left (capacity (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have endPf := Force.ap p hx
  exact Force.pad endPf (by omega)

theorem Registry.obtainSource (g : Registry Γ e) (m : Clause.reflect P ∈ tests.clauses)
    (sm : depth P ≤ 470) (uv : Pf Γ (entry e u v) h) (hx : Pf Γ (binary P x u) h) :
    Pf Γ (ex (ready P e.succ 0 u.succ)) (max 560 h+40) := by
  have s : depth (Clause.law (.reflect P)) ≤ 515 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*1)) 40)
  have a := g.read _ m
  rw [registered,reflectExact] at a
  rw [reflectExact] at s
  have b := a.specialise u (capacity (s.trans (by decide)))
  simp only [Line.rename_ex,Line.rename_and,ready,rename,renBinary] at b
  have law : Pf Γ ((andF (image e u) emptyTail).imp
      ((ex (binary P 0 u.succ)).imp (ex (ready P e.succ 0 u.succ)))) 554 := b
  have dom : Pf Γ (image e u) (h+12) :=
    Deriv.exI (p:=entry e.succ u.succ 0) v uv (of_decide_eq_true rfl)
  have old : Pf Γ (ex (binary P 0 u.succ)) (h+12) := by
    refine Deriv.exI x ?_ (capacity (by simp only [depth_ex,binary,depth_rename]; omega))
    rw [renBinary]
    exact hx
  have pre := dom.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have endPf := Force.ap (Force.ap law pre) old
  exact Force.pad endPf (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
