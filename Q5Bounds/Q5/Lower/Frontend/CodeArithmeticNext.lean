import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseBase

/-! # Reading the same successor row in two iteration graphs

To compare entries at j assume j is contained in the endpoint y.
If j is the successor of i then i belongs to y, so both records supply a row
at i. Also i is contained in y, so the induction hypothesis compares the
previous values. Neither implication requires transitivity of y.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open AddAdvance (successorTest)
open private AddSeed.orLeft from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase
variable {n d : Nat} {Γ : List (HF.Formula n)} {a b i j y x g h : Fin n}

private theorem selfMember (E : Basis Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have t := Order.AtRank.refl (k:=K) (by decide) (E.eq.push ((HF.Formula.mem a a).imp .bot)) a
    exact t.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

theorem earlierIndex (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (ij : Pf Γ (inside j y) 0) (t : Pf Γ (test y g h i) 0) :
    Pf Γ (.mem i y) 513 ∧ Pf Γ (compareAt g h i) 512 := by
  have atI : Pf Γ ((HF.Formula.mem i j).imp (.mem i y)) 2 :=
    (ij.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  refine ⟨ap atI (selfMember E (pad s (by decide))),?_⟩
  let m := HF.Formula.mem 0 i.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  have elem : Pf Δ m 0 := get List.mem_cons_self
  have disj : Pf Δ (orF m (.eq 0 i.succ)) 16 :=
    AddSeed.orLeft elem (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have next : Pf Δ (successor i.succ j.succ) 256 :=
    pad (AddSeed.raise m s) (by decide)
  have sub : Pf Δ ((HF.Formula.mem 0 j.succ).imp (.mem 0 y.succ)) 2 :=
    extra m (ij.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  have old : Pf Γ (inside i y) 290 :=
    (ap sub (ap (successorTest next 0).2 disj)).impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap t old) (by decide)

theorem addRead (rows : Pf Γ (AddAdvance.steps g y) 120) (m : Pf Γ (.mem i y) 513) :
    Pf Γ (AddAdvance.one g i) 520 := by
  have a : Pf Γ ((HF.Formula.mem i y).imp (AddAdvance.one g i)) 122 :=
    (rows.allE i).enlarge (max_le le_rfl (by change price (AddAdvance.steps g y) ≤ K; rw [price,AddAdvance.stepsDepth]; decide)) le_rfl
  exact pad (ap a m) (by decide)

theorem mulRead (rows : Pf Γ (MulAdvance.steps g x y) 120) (m : Pf Γ (.mem i y) 513) :
    Pf Γ (MulAdvance.one g x i) 520 := by
  have a : Pf Γ ((HF.Formula.mem i y).imp (MulAdvance.one g x i)) 122 :=
    (rows.allE i).enlarge (max_le le_rfl (by change price (MulAdvance.steps g x y) ≤ K; rw [price,MulAdvance.stepsDepth]; decide)) le_rfl
  exact pad (ap a m) (by decide)

namespace Next

abbrev up (i : Fin n) := i.succ.succ

def scope (Γ : List (HF.Formula n)) (y g h : Fin n) :=
  inside 0 (up y) :: test (up y) (up g) (up h) 1 :: successor 1 0 ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem retained (E : Basis Γ) : Basis (scope Γ y g h) :=
  ((E.fresh.fresh.push _).push _).push _

theorem carry {p : HF.Formula n} (t : Pf Γ p d) :
    Pf (scope Γ y g h) (rename Fin.succ (rename Fin.succ p)) d :=
  extra _ (extra _ (extra _ ((t.subst Fin.succ).subst Fin.succ)))

theorem read (E : Basis Γ) :
    Pf (scope Γ y g h) (.mem 1 (up y)) 513 ∧
    Pf (scope Γ y g h) (compareAt (up g) (up h) 1) 512 :=
  earlierIndex (j:=0) (retained E) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))

theorem close (t : Pf (scope Γ y g h) (compareAt (up g) (up h) 0) 7900) :
    Pf Γ (advance y g h) 8000 := by
  apply t.impI.impI.impI.allI.allI.enlarge
  · simp only [price,depth,testDepth,AddAdvance.succDepth,inside,compareAt,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  · decide

end Next
end Q5Bounds.Frontend.SetProof.Iteration
end
