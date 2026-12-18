import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularReflect

/-! # Regularity cofinal below the first moved point

For each α below κ take a level fixed pointwise. Reflection into the
graph domain proves the fixed level satisfies the bound on functions.
Moving the entire existential backwards supplies regular stages below κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

namespace Regular

private def test (U κ : Fin n) : HF.Formula n :=
  .all (.imp (functional 0) (rename (three 0 U.succ κ.succ) Orders.boundF))

private def stageAt (α κ : Fin n) : HF.Formula n :=
  ex (andF (Order.Compose.level α.succ 0) (test 0 κ.succ))

private theorem szTest (U κ : Fin n) : depth (test U κ) ≤ 150 := by
  have h : depth Orders.boundF ≤ 110 := by decide +kernel
  have k : depth (functional (0 : Fin (n+1))) ≤ 70 := of_decide_eq_true rfl
  rw [test,depth,depth,depth_rename]
  omega

private theorem szStage (α κ : Fin n) : depth (stageAt α κ) ≤ 200 := by
  have h := szTest 0 κ.succ
  have k := Order.Compose.levelDepth α.succ 0
  rw [stageAt,depth_ex,depth_and]
  omega

private theorem atLevel (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48) :
    Pf Γ (test U κ) (2^238+606) := by
  let j := Order.added (functional (0 : Fin (n+1))) Γ
  have h := (s.map j).bounds (b:=0) (U:=U.succ) (carry j pt) (carry j ds)
    (get List.mem_cons_self)
  exact (done h).imp.all (small (szTest U κ))

private theorem witness (s : Regular Γ E R κ l) (α : Fin n)
    (lo : Pf Γ (.mem α κ) 0) :
    Pf Γ (stageAt α κ) (2^238+800) := by
  let F := andF (entry E.succ 0 0) (.all (.imp (.mem 0 1) (entry E.succ.succ 0 0)))
  let P := andF (Order.Compose.level α.succ 0) F
  have f : depth F ≤ 100 := of_decide_eq_true rfl
  have row : Hit Γ (ex P) (2^238) := by
    refine ⟨s.level (Force.sameContext Γ) α lo,?_⟩
    have k := Order.Compose.levelDepth α.succ 0
    unfold P
    rw [depth_ex,depth_and]
    omega
  let Δ := P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (F :: Δ) := fun _ h =>
    .tail _ (.tail _ (List.mem_map_of_mem h))
  have desc : Hit (F :: Δ) F 0 := ⟨get List.mem_cons_self,row.opened.right.size⟩
  have all := (s.map j).atLevel (U:=0) desc.left.pf (pad desc.right.pf (by decide))
  have tt : Pf Δ (test 0 κ.succ) (2^238+610) :=
    (row.opened.right.pf.cut all).enlarge (by
      have t := szTest 0 κ.succ
      simp only [price,K,depth]
      omega) (by decide)
  have claim : Order.Compose.Goal Δ (rename Fin.succ (stageAt α κ)) (2^238+646) := by
    rw [stageAt,Line.rename_ex]
    refine Goal.witness (d:=2^238+634) 0 ?_
    simp only [Line.rename_comp,Line.rename_and,Order.Compose.renLevel,test,rename,
      SetArithmetic.three_map]
    exact (done row.opened.left.pf).leftRight (done tt)
  exact pad (row.elim (p:=stageAt α κ) claim (small (szStage ..))) (by decide)

theorem regular (s : Regular Γ E R κ l)
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (ne : Pf Γ (ex (.mem 0 κ.succ)) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238)) :
    Pf Γ (Orders.regularF κ) (2^239) := by
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have stage := (s.map j).witness 0 (get List.mem_cons_self)
  have combined := (done ord).leftRight ((done ne).leftRight ((done lim).leftRight
    (done stage).imp.all))
  exact pad (combined (small (Order.Compose.regDepth κ))) (by decide)

private theorem cofinal (s : Regular Γ E R κ l)
    (reg : Pf Γ (Orders.regularF κ) (2^239))
    (lo : Pf Γ (.mem x κ) 0) :
    Pf Γ (binary Orders.above x κ) (2^239+128) := by
  have size : depth Orders.above ≤ 220 := by
    have h := Order.regularDepth
    simp only [Orders.above,depth_ex,depth_and,depth,depth_rename]
    omega
  have mv := applyTwo (size.trans (by decide)) s.above (s.fixed (Force.sameContext Γ) x lo) s.edge
  have back := mv.right (capGap (by simp only [depth_and,depth,binary,depth_rename]; omega))
  have above : Pf Γ (binary Orders.above x l) (2^239+60) := by
    have sm : depth (binary Orders.above x l) ≤ 430 := by rw [binary,depth_rename]; omega
    rw [binary,Orders.above,Line.rename_ex] at sm ⊢
    refine Goal.witness (d:=2^239+48) κ ?_ sm
    simp only [Line.rename_and,rename,Line.rename_comp]
    exact (done lo).leftRight ((done s.critical).leftRight (done reg))
  exact pad (ap back above) (by decide)

theorem limitStage (s : Regular Γ E R κ l)
    (ord : Pf Γ (ordinalFormula κ) (2^238))
    (ne : Pf Γ (ex (.mem 0 κ.succ)) (2^238))
    (lim : Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238)) :
    Pf Γ (atIndex Orders.limitStage κ) (2^240) := by
  have reg := s.regular ord ne lim
  let j := Order.added (HF.Formula.mem 0 κ.succ) Γ
  have high := carry j reg
  rw [Orders.regularF,Line.rename_comp] at high
  have co := (s.map j).cofinal (x:=0) high (get List.mem_cons_self)
  have c := (done reg).leftRight (done co).imp.all
  have sz : depth (atIndex Orders.limitStage κ) ≤ 430 := by
    have h := Order.regularDepth
    simp only [atIndex,Orders.limitStage,Orders.above,depth_ex,depth_and,depth,depth_rename]
    omega
  exact pad (c sz) (by decide)

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
