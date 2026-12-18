import Q5Bounds.Q5.Lower.Frontend.CodePermutationRead
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # Inserting an entry at an actual pair code -/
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

open Order.Compose (Goal done Hit)

theorem renEnds (f : Fin n → Fin m) :
    rename f (ends t G M T z x y) = ends t (f G) (f M) (f T) (f z) (f x) (f y) := by
  change rename f (andF (ordered x y z) (report t G M T x y)) = _
  rw [Line.rename_and,renReport]; rfl

/-- The converse of readEntry uses the actual Kuratowski code in M. -/
theorem insertEntry (h : Pf Γ (graph t G M T) 0) (o : Pf Γ (ordered x y z) 48)
    (m : Pf Γ (.mem z M) e) (r : Pf Γ (report t G M T x y) d) :
    Pf Γ (entry G x y) (max d e + 250) := by
  have p : Goal Γ (admits t G M T z) (max 48 d+24+12+12) := by
    unfold admits
    apply Goal.witness x
    rw [Line.rename_ex]
    apply Goal.witness y
    rw [renEnds,renEnds]
    exact (done o).leftRight (done r)
  have s := depEnds t G.succ.succ M.succ.succ T.succ.succ z.succ.succ 1 0
  have a : Hit Γ (iffF (.mem z G) (andF (.mem z M) (admits t G M T z))) 26 := by
    refine ⟨graphAt h z,?_⟩
    simp only [iffF,admits,depth_ex,depth_and,depth]; omega
  have k := (done m).leftRight p
  have z' := a.right.ap (k (by simp only [admits,depth_ex,depth_and,depth]; omega))
  exact pad (Decide.Graph.entryIntro o z'.pf) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
