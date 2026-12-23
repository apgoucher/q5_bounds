import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCase
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCGaps
import Q5Bounds.Q5.Lower.UniformOrders

/-! # Depth of the critical forcing tests

The forcing translation increases depth by at most four per logical
constructor. Renaming the large atomic predicates is costed separately.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution seqFormula dcFormula)
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (three)

theorem forceDepth {n r} (φ : HF.Formula r) (p c d : Fin n) (σ : Fin r → Fin n) :
    depth (atomic.translate φ p c d σ) ≤ 86 + 4 * depth φ := by
  induction φ generalizing n with
  | bot => simp only [Atomic.translate,depth]; decide
  | eq =>
    rw [Atomic.translate,depth_rename,depth]
    decide +kernel
  | mem =>
    rw [Atomic.translate,depth_rename,depth]
    decide +kernel
  | imp φ ψ ih jh =>
    have lo := ih 0 c.succ d.succ (Fin.succ ∘ σ)
    have hi := jh 0 c.succ d.succ (Fin.succ ∘ σ)
    have short : depth (entry d.succ 0 p.succ) ≤ 86 := of_decide_eq_true rfl
    rw [Atomic.translate]
    simp only [depth]
    omega
  | all φ ih =>
    have lo := ih p.succ c.succ d.succ (Fin.cases 0 (Fin.succ ∘ σ))
    rw [Atomic.translate,depth,depth]
    omega

private theorem depAll (p : HF.Formula 4) (h : depth p ≤ 486) :
    depth (.all (.imp (.mem 0 1) p)) ≤ 500 := by
  rw [depth,depth,depth,Nat.zero_max]
  omega

private theorem allOrder : depth allForceDC ≤ 500 := by
  have h := forceDepth dcFormula (0 : Fin 4) 1 2 Atomic.slots
  have c : depth dcFormula ≤ 100 := by decide +kernel
  exact depAll _ (h.trans (by omega))

private theorem sets :
    depth (Orders.setF Orders.carrierF) ≤ 430 ∧ depth (Orders.setF Orders.edgeF) ≤ 430 :=
  ⟨Orders.dep_set _ ((Orders.dep_relation (1 : Fin 2) 0 0).trans (by decide)),
    Orders.dep_set _ Orders.dep_edge⟩

private theorem lim : depth Orders.limitStage ≤ 200 := by
  simp only [Orders.limitStage,Orders.above,depth,depth_and,depth_ex,depth_rename]
  decide +kernel

private theorem order_bound (C : HF.Formula 4) (d : depth C ≤ 200) (P : HF.Formula 3) (Q : HF.Formula 3)
    (a : depth P ≤ 500) (b : depth Q ≤ 430) :
    depth (.all (.imp (.mem 0 3) (.imp C
      (ex (andF (SetArithmetic.rename (three 0 1 1) Q)
        (SetArithmetic.rename (three 2 3 0) P))))) : HF.Formula 3) ≤ 520 := by
  simp only [depth,depth_ex,depth_and,depth_rename]
  omega

private theorem good_bound (L : HF.Formula 1) (E F : HF.Formula 2)
    (f : depth L ≤ 200) (b : depth E ≤ 430) (d : depth F ≤ 430) (P : HF.Formula 3) (a : depth P ≤ 520) :
    depth (andF L (ex (ex
      (andF (SetArithmetic.rename (SetArithmetic.two 0 2) E)
        (andF (SetArithmetic.rename (SetArithmetic.two 1 2) F) P)))) :
      HF.Formula 1) ≤ 550 := by
  simp only [depth_and,depth_ex,depth_rename]
  omega

theorem goodHeadDepth : depth goodHead ≤ 550 :=
  good_bound _ _ _ lim sets.1 sets.2 dcOrder (order_bound _ (Orders.dep_coord (0 : Fin 4)) allForceDC Checks.formula allOrder Checks.small)

private theorem joint (P Q : HF.Formula 1) (p : depth P ≤ 530) (q : depth Q ≤ 550) :
    depth (andF P (andF Q (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0)
      (andF (.mem 0 2) (SetArithmetic.rename (fun _ => 0) Q)))))))) ≤ 571 := by
  simp only [depth,depth_and,depth_ex,depth_rename]
  omega

private theorem pairBound (L X Y : HF.Formula 1) (Z : HF.Formula 2) (l : depth L ≤ 200)
    (x : depth X ≤ 10) (y : depth Y ≤ 10) (z : depth Z ≤ 500) :
    depth (andF (andF X (andF Y (.all Z))) L) ≤ 530 := by
  simp only [depth_and,depth]
  omega

/-- Leaves room for the enclosing bounded existential used by the movement test. -/
theorem stageTight : depth dcStage ≤ 571 := by
  have x := caseDepth
  have y : depth (Q5Bounds.Theory.ordinalFormula 0 : HF.Formula 1) ≤ 10 := by decide
  have z : depth (.all (.imp (.mem 0 1) between) : HF.Formula 1) ≤ 10 := by decide
  exact joint _ _ (pairBound _ _ _ _ lim y z x) goodHeadDepth

theorem stageDepth : depth dcStage ≤ 580 := stageTight.trans (by decide)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
