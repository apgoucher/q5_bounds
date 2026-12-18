import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRowPayload
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRowBase
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseOpen

/-! # Comparing a pair of product steps

Open the three witnesses in each graph separately. Their indices need
only be successors of the same old index. Move their new entries to the
given successor, compare the two sums, and conclude by functionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GroundMatrix.Terms.Addition (uniqueF)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open MulAdvance (node one body bodyDepth scope up liftSlot witness carry openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h i j x u v k l w z : Fin n}

open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private structure MulPair (Γ : List (HF.Formula n)) (g h i j : Fin n) : Prop where
  law : Order.closed n uniqueF ∈ Γ
  env : Basis Γ
  left : Pf Γ (functional g) 120
  right : Pf Γ (functional h) 120
  succ : Pf Γ (successor i j) 0
  prev : Pf Γ (compareAt g h i) 512

private theorem MulPair.next (a : MulPair Γ g h i j) (t : HF.Formula (n+1)) :
    MulPair (t :: Γ.map (rename Fin.succ)) g.succ h.succ i.succ j.succ :=
  ⟨.tail _ (Opening.freshLaw a.law),a.env.fresh.push t,AddSeed.raise t a.left,AddSeed.raise t a.right,
    AddSeed.raise t a.succ,AddSeed.raise t a.prev⟩

private theorem MulPair.opened (a : MulPair Γ g h i j) (p : HF.Formula (n+3)) :
    MulPair (scope Γ p) (liftSlot g) (liftSlot h) (liftSlot i) (liftSlot j) :=
  ((a.next (ex (ex p))).next (ex p)).next p

private theorem MulPair.agree (a : MulPair Γ g h i j) (u' : Pf Γ (node g x i u k w) 0)
    (v' : Pf Γ (node h x i v l z) 0) : Pf Γ (compareAt g h j) 1546 := by
  have p := mulRowData u'
  have q := mulRowData v'
  have e := atPrevious a.prev p.old q.old
  have y := mulRowSum a.law a.env e p.sum q.sum
  have f := nextEntry a.env a.succ p.succ p.last
  have t := nextEntry a.env a.succ q.succ q.last
  exact compareEntries (d:=1514) a.env a.left a.right (pad f (by decide)) (pad t (by decide)) y

private theorem MulPair.rightStep (a : MulPair Γ g h i j) (p : Pf Γ (node g x i u k w) 0)
    (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 1690 := by
  let t := body h x i
  have p' : Pf (scope Γ t)
      (node (liftSlot g) (liftSlot x) (liftSlot i) (liftSlot u) (liftSlot k) (liftSlot w)) 0 := by
    have z := carry p t
    unfold up at z
    rw [CodeInduction.Line.rename_comp,CodeInduction.Line.rename_comp] at z
    exact z
  have c := (a.opened t).agree (v:=2) (l:=1) (z:=0) p' (witness Γ t)
  exact openThree (u:=t) (p:=compareAt g h j) (e:=1546) r c (bodyDepth ..)
    (of_decide_eq_true rfl)

private theorem MulPair.both (a : MulPair Γ g h i j) (l : Pf Γ (one g x i) 520)
    (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 1834 := by
  let t := body g x i
  have r' : Pf (scope Γ t) (one (liftSlot h) (liftSlot x) (liftSlot i)) 520 := by
    have z := carry r t
    unfold up at z
    rw [CodeInduction.Line.rename_comp,CodeInduction.Line.rename_comp] at z
    exact z
  have c := (a.opened t).rightStep (u:=2) (k:=1) (w:=0) (x:=liftSlot x) (witness Γ t) r'
  exact openThree (u:=t) (p:=compareAt g h j) (e:=1690) l c (bodyDepth ..)
    (of_decide_eq_true rfl)

theorem mulRow (a : Order.closed n uniqueF ∈ Γ) (E : Basis Γ)
    (fg : Pf Γ (functional g) 120) (fh : Pf Γ (functional h) 120)
    (s : Pf Γ (successor i j) 0) (prev : Pf Γ (compareAt g h i) 512)
    (l : Pf Γ (one g x i) 520) (r : Pf Γ (one h x i) 520) : Pf Γ (compareAt g h j) 7900 :=
  pad (MulPair.both ⟨a,E,fg,fh,s,prev⟩ l r) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
