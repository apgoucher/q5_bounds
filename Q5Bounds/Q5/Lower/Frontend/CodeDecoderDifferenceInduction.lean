import Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferencePositive

/-! # Numerical induction for order and positive differences

Advance a witnessed sum and use the successor test to retain the
order bound on its output. Read off membership and subset inclusion
from the other conjunct of the same inductive predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

private theorem initial (A : Data Γ) (nx : Pf Γ (number x) 512) (h : Pf Γ (empty i) 24) :
    Pf Γ (point x i) 4158 := by
  have r : Pf Γ (before x x) 4 :=
    right (A.basis.env.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have g := emitSum (Unpair.sumZero A.basis.env (pad nx (by decide)) h) (pad r (by decide))
  let q := HF.Formula.mem x i
  let p := positive x i
  have e : Pf Γ (q.imp .bot) 26 := (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have t := extra (p.imp .bot) (ap (extra _ e) m)
  have u : Pf Γ (q.imp p) 64 := by
    apply t.impI.classical.impI.enlarge _ (by decide)
    have a := posSize x i
    simp only [q,p,price,depth,K,GroundMatrix.Terms.Addition.cap]
    omega
  exact g.andI u (fit ((pointSize ..).trans (by decide)))

private theorem sumStep (A : Data Γ) (s : Pf Γ (successor i j) 24) (h : Pf Γ (sum x i) 75) :
    Pf Γ (sum x j) 1452 := by
  refine takeSum (p:=sum x j) (e:=1404) h ((sumSize ..).trans (by decide)) ?_
  intro m Δ f k y a b
  rw [sumMap]
  have ny := plusNumber a
  refine Values.pickSucc (p:=sum (f x) (f j)) (e:=1356) (A.map k) (pad ny (by decide))
    ((sumSize ..).trans (by decide)) ?_
  intro l Θ g h' z nz sy
  rw [sumMap]
  have p := Unpair.advanceSum ((A.map k).map h') (pad (plusMap h' a) (by decide))
    (succMap h' (succMap k s)) sy
  have q := ap (successorTest (pad sy (by decide)) (g (f x))).2 (carry h' b)
  have v : Pf Θ (before (g (f x)) z) 296 :=
    left q (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact emitSum p (pad v (by decide))

private theorem step (A : Data Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (point x i) 51) : Pf Γ (point x j) 6760 := by
  have r := fit ((pointSize x i).trans (by decide))
  exact (sumStep A s (h.left r)).andI (positiveStep A nx s (h.right r))
    (fit ((pointSize x j).trans (by decide)))

theorem induct (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) : Pf Γ (point x y) 7456 := by
  have c : Values.Cases Γ (point 1 0) x 6760 := by
    refine ⟨(pointSize ..).trans (by decide),?_,?_⟩
    · intro m Δ f k i e
      rw [testAt]
      exact pad (initial (A.map k) (num k nx) e) (by decide)
    intro m Δ f k i j s h
    rw [testAt] at h ⊢
    exact step (A.map k) (num k nx) s h
  rw [← testAt]
  exact c.induct A.seed I ny

theorem strict (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) :
    Pf Γ (positive x y) 7481 :=
  ap ((induct A I nx ny).right (fit ((pointSize ..).trans (by decide)))) h

theorem forward (A : Data Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) : Pf Γ (gap x y) 65536 :=
  pad ((strict A I nx ny h).left (fit ((posSize ..).trans (by decide)))) (by decide)

theorem trans (A : Data Γ) (I : Ind Γ) (ny : Pf Γ (number y) 512)
    (nz : Pf Γ (number z) 512) (l : Pf Γ (.mem x y) 48) (r : Pf Γ (.mem y z) 48) :
    Pf Γ (.mem x z) 65536 :=
  pad (atMember ((strict A I ny nz r).right (fit ((posSize ..).trans (by decide)))) l) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
