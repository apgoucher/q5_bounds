import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticFirst
import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance

/-! # Comparing sums at a product step

A step carries a sum with the previous product on the left. After
transporting this argument, the two sums have the same inputs. One
specialization of the closed addition uniqueness law compares their
outputs. This works for arbitrary slots, including coincident slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms.Addition (cap uniqueF)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open AddAdvance (Agree graph graphDepth succDepth)
open MulAdvance (node nodeDepth one body bodyDepth scope up liftSlot witness carry openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h i j x u v k l w z : Fin n}

structure MulRowData (Γ : List (HF.Formula n)) (g x i u k w : Fin n) : Prop where
  old : Pf Γ (entry g i u) 24
  succ : Pf Γ (successor i k) 48
  sum : Pf Γ (graph u x w) 72
  last : Pf Γ (entry g k w) 72

theorem mulRowData (p : Pf Γ (node g x i u k w) 0) : MulRowData Γ g x i u k w := by
  have a : price (node g x i u k w) ≤ K := by rw [price,nodeDepth]; decide
  have b : price (andF (successor i k) (andF (graph u x w) (entry g k w))) ≤ K := by
    simp only [price,depth_and,succDepth,graphDepth,entryDepth]
    decide
  have c : price (andF (graph u x w) (entry g k w)) ≤ K := by
    rw [price,depth_and,graphDepth,entryDepth]
    decide
  have q := p.right a
  have r := q.right b
  exact ⟨p.left a,q.left b,r.left c,r.right c⟩

private theorem moveSum (E : Basis Γ) (e : Pf Γ (.eq u v) 518)
    (s : Pf Γ (graph u x w) 72) : Pf Γ (graph v x w) 1512 := by
  have a : Agree Γ (three u x w) (three v x w) 523 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.eq e⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq x) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq x) (by decide)⟩
    · exact ⟨pad (Order.AtRank.refl (k:=K) (by decide) E.eq w) (by decide),pad (Order.AtRank.refl (k:=K) (by decide) E.eq w) (by decide)⟩
  have h := congrFull E (graph (0 : Fin 3) 1 2) (by rw [graphDepth]; decide) _ _ a (by decide)
  rw [graphDepth] at h
  have b : Pf Γ ((graph u x w).imp (graph v x w)) 1511 := h
  exact ap b s

private def sumLaw : HF.Formula 4 :=
  .imp (graph 3 2 1) (.imp (graph 3 2 0) (.eq 1 0))

private theorem atSum (a : Order.closed n uniqueF ∈ Γ) (v x w z : Fin n) :
    Pf Γ ((graph v x w).imp ((graph v x z).imp (.eq w z))) 8 := by
  have u : Pf Γ (rename Fin.elim0 (universals 0 4 sumLaw)) 0 := get a
  let σ : Fin 4 → Fin n := Fin.cases z (Fin.cases w (Fin.cases x (Fin.cases v Fin.elim0)))
  exact Deriv.specialiseBlock (n:=0) (m:=4) (p:=sumLaw) (ρ:=Fin.elim0) u σ (fun i => i.elim0)
    (by simp only [price,sumLaw,depth,graphDepth]; decide)

theorem mulRowSum (a : Order.closed n uniqueF ∈ Γ) (E : Basis Γ)
    (e : Pf Γ (.eq u v) 518) (s : Pf Γ (graph u x w) 72) (t : Pf Γ (graph v x z) 72) :
    Pf Γ (.eq w z) 1514 :=
  ap (ap (atSum a v x w z) (moveSum E e s)) t

end Q5Bounds.Frontend.SetProof.Iteration
end
