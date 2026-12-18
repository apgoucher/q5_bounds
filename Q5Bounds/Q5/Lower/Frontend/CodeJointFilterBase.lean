import Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # A bounded ground filter for forced Separation

Use the source name A and four predicate parameters. Each retained
child t is tagged by a singleton condition r at which it is active and
the predicate is forced. The level bound applies to the whole row.
For joint adjunction A already contains the new unconditionally active
child. The same filter syntax accommodates the eight row predicates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

def row (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j t z r : Fin n) :=
  andF (VonNeumannArithmetic.ordered t z j) (andF (doubleton r r z)
    (andF (Force.valid w r) (andF (Atoms.EqLogic.active w r t A) (tr w r (Fin.cases t ρ) P))))

abbrev up (i : Fin n) := i.succ.succ.succ

def test (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j : Fin n) :=
  ex (ex (ex (row P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0)))

/-- Slots are row, source, the four parameters, carrier, order and names. -/
def body (P : HF.Formula 5) : HF.Formula 9 :=
  test P ⟨6,7,8⟩ 1 (Fin.cases 2 (three 3 4 5)) 0

def slots (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n) : Fin 8 → Fin n :=
  Fin.cases A (Fin.cases (ρ 0) (Fin.cases (ρ 1) (Fin.cases (ρ 2)
    (Fin.cases (ρ 3) (three w.carrier w.order w.names)))))

theorem renRow (f : Fin n → Fin m) :
    rename f (row P w A ρ j t z r) =
    row P (w.map f) (f A) (f ∘ ρ) (f j) (f t) (f z) (f r) := by
  have s : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [row,Line.rename_and,Line.rename_and,Line.rename_and,Line.rename_and,
    tr,Line.Ground.renameTranslate,s]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test P w A ρ j) = test P (w.map f) (f A) (f ∘ ρ) (f j) := by
  rw [test,Line.rename_ex,Line.rename_ex,Line.rename_ex,renRow]
  rfl

theorem atSlots (P : HF.Formula 5) (w : Site n) (A j : Fin n) (ρ : Fin 4 → Fin n) :
    rename (Fin.cases j (slots w A ρ)) (body P) = test P w A ρ j := by
  let f : Fin 9 → Fin n := Fin.cases j (slots w A ρ)
  have s : f ∘ (Fin.cases 2 (three 3 4 5) : Fin 4 → Fin 9) = ρ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [body,renTest,s]
  rfl

theorem rowDepth (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j t z r : Fin n) : depth (row P w A ρ j t z r) ≤ 98 + 4*depth P := by
  have k : depth (tr w r (Fin.cases t ρ) P) ≤ 86 + 4*depth P := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have a := activeDepth w r t A
  have l : depth (VonNeumannArithmetic.ordered t z j) ≤ 60 := of_decide_eq_true rfl
  have u : depth (doubleton r r z) ≤ 60 := of_decide_eq_true rfl
  simp only [row,depth_and,Force.valid,depth]
  omega

theorem testDepth (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (j : Fin n) : depth (test P w A ρ j) ≤ 107 + 4*depth P := by
  have s := rowDepth P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0
  simp only [test,depth_ex]
  omega

theorem roomForRow {R : HF.Formula n} (s : depth R ≤ 40000) : price R ≤ K := by
  unfold price K
  omega

theorem bodyDepth (s : depth P ≤ 9000) : depth (body P) ≤ 36107 :=
  (testDepth P _ _ _ _).trans (by omega)

theorem selected (s : depth P ≤ 9000)
    (law : Order.closed n (PathSeparate.sepF (body P)) ∈ Γ) (w : Site n)
    (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (rename (Fin.cases L (slots w A ρ)) (PathSeparate.schema (body P))) 18 :=
  Foundation.reopenAt (p:=PathSeparate.schema (body P)) (Fin.cases L (slots w A ρ))
    (by rw [PathSeparate.schemaDepth]; have := bodyDepth s; omega) law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
