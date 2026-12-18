import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept
import Q5Bounds.Q5.Lower.Frontend.CodeSetActive

/-! # An active retained row satisfies the forced predicate

The tag cannot be empty. Its two singleton descriptions identify the
witnesses, so downward closure applies at the current condition. -/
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

open Decide Q5Bounds.Choice.SetForcing
variable {q x : Fin n}

private theorem transport (E : Order.EqEnv Γ) (e : Pf Γ (.eq x r) 128)
    (l : Pf Γ (edge w q x) 72) : Pf Γ (edge w q r) 1024 := by
  have k : ∀ i, Pf Γ (.eq (three w.order q x i) (three w.order q r i)) 128 :=
    Fin.cases (pad (E.refl _) (by decide)) (Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases e (fun i => i.elim0)))
  have g := E.substitute (entry (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three w.order q x) (three w.order q r) k
  rw [Graph.entryEq,Graph.entryEq] at g
  exact pad (ap g l) (of_decide_eq_true rfl)

theorem link (E : Order.EqEnv Γ) (a : Pf Γ (mark w q z) 24)
    (c : Pf Γ (doubleton r r z) 48) : Pf Γ (edge w q r) 2048 := by
  have ne : Pf Γ (N (empty z)) 100 := by
    have e : Pf (empty z :: Γ) (empty z) 0 := get List.mem_cons_self
    have no : Pf (empty z :: Γ) (N (.mem r z)) 2 :=
      (e.allE r).enlarge (of_decide_eq_true rfl) le_rfl
    exact (ap no (Order.extra _ (E.leftMem c))).impI.enlarge (of_decide_eq_true rfl) (by decide)
  let B := andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))
  have u : Pf Γ (ex B) 101 := ap a ne
  have i := Order.added B Γ
  have b : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have d : Pf _ (doubleton r.succ r.succ z.succ) 48 := carry i c
  have h := Order.singletonOut d ((E.map i).leftMem
    (pad (b.left (of_decide_eq_true rfl)) (by decide)))
  have m := ((b.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)
  have o := transport (w:=w.map Fin.succ) (q:=q.succ) (E.map i) (pad h (by decide)) m
  exact pad (u.exE (q:=edge w q r) o (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
