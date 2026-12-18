import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterBase

/-! # Opening and reading the ground filter

The bound L is supplied independently of A, the site and the four
parameters. The witness equation can be used in either direction
after a fresh slot is opened. -/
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
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Order.Compose (iffF)
abbrev twice (i : Fin n) := i.succ.succ

def clause (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (h j : Fin n) :=
  iffF (.mem j h) (andF (.mem j L) (test P w A ρ j))

def spec (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (h : Fin n) :=
  HF.Formula.all (clause P (w.map Fin.succ) L.succ A.succ (Fin.succ ∘ ρ) h.succ 0)

def choose (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n) :=
  ex (spec P (w.map Fin.succ) L.succ A.succ (Fin.succ ∘ ρ) 0)

theorem renClause (f : Fin n → Fin m) :
    rename f (clause P w L A ρ h j) =
      clause P (w.map f) (f L) (f A) (f ∘ ρ) (f h) (f j) := by
  simp only [clause,iffF,Line.rename_and,rename,renTest]

theorem renSpec (f : Fin n → Fin m) :
    rename f (spec P w L A ρ h) =
      spec P (w.map f) (f L) (f A) (f ∘ ρ) (f h) := by
  rw [spec,rename,renClause]
  rfl

theorem renChoose (f : Fin n → Fin m) :
    rename f (choose P w L A ρ) =
      choose P (w.map f) (f L) (f A) (f ∘ ρ) := by
  rw [choose,Line.rename_ex,renSpec]
  rfl

theorem shape (P : HF.Formula 5) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n) :
    rename (Fin.cases L (slots w A ρ)) (PathSeparate.schema (body P)) =
      choose P w L A ρ := by
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (slots w A ρ))) : Fin 11 → Fin (n+2)) ∘ PathSeparate.indices 8 =
      Fin.cases 0 (slots (w.map twice) (twice A) (twice ∘ ρ)) := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl fun i => i.elim0)))))))))
  simp only [PathSeparate.schema,Line.rename_ex,rename,Line.rename_and,Line.rename_comp,e,atSlots]
  rfl

theorem separate (s : depth P ≤ 9000)
    (law : Order.closed n (PathSeparate.sepF (body P)) ∈ Γ) (w : Site n)
    (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (choose P w L A ρ) 18 := by
  rw [← shape]
  exact selected s law w L A ρ

theorem clauseDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (h j : Fin n) : depth (clause P w L A ρ h j) ≤ 36114 := by
  have a := testDepth P w A ρ j
  simp only [clause,iffF,depth_and,depth]
  omega

theorem specDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (h : Fin n) : depth (spec P w L A ρ h) ≤ 36115 :=
  Nat.succ_le_succ (clauseDepth s _ _ _ _ _ _)

theorem chooseDepth (s : depth P ≤ 9000) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) : depth (choose P w L A ρ) ≤ 36118 := by
  rw [choose,depth_ex]
  exact Nat.add_le_add_right (specDepth s ..) 3

theorem atRow (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d) (j : Fin n) :
    Pf Γ (clause P w L A ρ h j) (d+2) := by
  have q := (u.allE j).enlarge (max_le le_rfl
    (roomForRow ((specDepth s w L A ρ h).trans (by decide)))) le_rfl
  rw [renClause] at q
  exact q

theorem read {e : Nat} (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d)
    (a : Pf Γ (.mem j h) e) :
    Pf Γ (.mem j L) (max d e+51) ∧ Pf Γ (test P w A ρ j) (max d e+51) := by
  have b := roomForRow ((clauseDepth s w L A ρ h j).trans (by decide))
  have q := ap ((atRow s u j).left b) a
  have z : price (andF (.mem j L) (test P w A ρ j)) ≤ K := by
    apply roomForRow
    have := testDepth P w A ρ j
    rw [depth_and,depth]; omega
  exact ⟨pad (q.left z) (by omega),pad (q.right z) (by omega)⟩

theorem write {e k : Nat} (s : depth P ≤ 9000) (u : Pf Γ (spec P w L A ρ h) d)
    (a : Pf Γ (.mem j L) e) (t : Pf Γ (test P w A ρ j) k) :
    Pf Γ (.mem j h) (max d (max e k)+27) := by
  have b := roomForRow ((clauseDepth s w L A ρ h j).trans (by decide))
  have z : price (andF (.mem j L) (test P w A ρ j)) ≤ K := by
    apply roomForRow
    have := testDepth P w A ρ j
    rw [depth_and,depth]; omega
  exact pad (ap ((atRow s u j).right b) (a.andI t z)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
