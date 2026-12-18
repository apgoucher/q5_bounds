import Q5Bounds.Q5.Lower.Frontend.CodePatch
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticSeparate
import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules

/-! # Three witnesses for the product graph

Both an arithmetic iteration and a single multiplication step open three
witnesses. Their continuations use exactly the same renaming and incur
three existential eliminations. The outer three witnesses are the graph,
the empty index, and the empty initial value. The inner witnesses are
the previous product, the next index, and the next product.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

abbrev up (p : HF.Formula n) : HF.Formula (n+3) :=
  rename Fin.succ (rename Fin.succ (rename Fin.succ p))

abbrev liftSlot (i : Fin n) := i.succ.succ.succ

def scope (Γ : List (HF.Formula n)) (u : HF.Formula (n+3)) :=
  u :: (ex u :: (ex (ex u) :: Γ.map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)

theorem carry (a : Pf Γ p d) (u : HF.Formula (n+3)) :
    Pf (scope Γ u) (up p) d :=
  AddSeed.raise u (AddSeed.raise (ex u) (AddSeed.raise (ex (ex u)) a))

theorem witness (Γ : List (HF.Formula n)) (u : HF.Formula (n+3)) :
    Pf (scope Γ u) u 0 := get List.mem_cons_self

theorem openThree {u : HF.Formula (n+3)} (a : Pf Γ (ex (ex (ex u))) d)
    (b : Pf (scope Γ u) (up p) e) (hu : depth u ≤ 128) (hp : depth p ≤ 128) :
    Pf Γ p (max d e + 144) := by
  let Δ := ex (ex u) :: Γ.map (rename Fin.succ)
  let Θ := ex u :: Δ.map (rename Fin.succ)
  have l : Pf Δ (ex (ex u)) 0 := get List.mem_cons_self
  have r : Pf Θ (ex u) 0 := get List.mem_cons_self
  have h := r.exE (q:=rename Fin.succ (rename Fin.succ p)) b
    (by rw [price,depth_ex]; unfold K cap; omega)
    (by simp only [price,depth_rename,K,cap]; omega)
  have s := l.exE (q:=rename Fin.succ p) h
    (by simp only [price,depth_ex,K,cap]; omega)
    (by simp only [price,depth_rename,K,cap]; omega)
  exact pad (a.exE (q:=p) s (by simp only [price,depth_ex,K,cap]; omega)
    (by unfold price K cap; omega)) (by omega)

theorem packThree {u : HF.Formula (n+3)} (i j k : Fin n) (hu : depth u ≤ 128)
    (a : Pf Γ (rename (atSlot k)
      (rename (Fin.cases 0 (Fin.succ ∘ atSlot j))
      (rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot i))) u))) d) :
    Pf Γ (ex (ex (ex u))) (d+36) := by
  let x := rename (Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ atSlot i))) u
  let y := rename (Fin.cases 0 (Fin.succ ∘ atSlot j)) x
  have b : Pf Γ (ex y) (d+12) := Deriv.exI k a
    (by simp only [price,depth_ex,y,x,depth_rename,K,cap]; omega)
  have c : Pf Γ (ex (ex x)) (d+24) := Deriv.exI j b
    (by simp only [price,depth_ex,x,depth_rename,K,cap]; omega)
  exact Deriv.exI i c (by simp only [price,depth_ex,K,cap]; omega)

end Q5Bounds.Frontend.SetProof.MulAdvance
end
