import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularBound

/-! # Reflecting a bad relation into the domain

Use coverage for the level and the critical point. Only the reflected
witness needs an image, which is supplied by totality on the domain.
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

private theorem member (s : Regular Γ E R κ l) (ar : Pf Γ (entry E a b) d) :
    Pf Γ (.mem a R) (d+15) := by
  have h : Pf Γ (image E a) (d+12) :=
    Deriv.exI (p:=entry E.succ a.succ 0) b ar (of_decide_eq_true rfl)
  have c : Pf Γ ((image E a).imp (.mem a R)) 2 :=
    (s.inside.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap c h) (by omega)

private theorem applyReflect (sz : depth P ≤ 150)
    (law : Pf Γ (atIndex (Binary.law P) R) 0)
    (domain : Pf Γ (.mem U R) 39) (critical : Pf Γ (.mem κ R) (2^238+15))
    (bad : Pf Γ (rename (three b U κ) P) 24) :
    Hit Γ (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) P)))
      (2^238+50) := by
  have request : Pf Γ (ex (rename (three 0 U.succ κ.succ) P)) 36 := by
    refine Deriv.exI b ?_ (capGap (by rw [depth_ex,depth_rename]; omega))
    rw [Line.rename_comp,SetArithmetic.three_map]
    exact bad
  have t : Hit Γ (atIndex (Binary.law P) R) 0 := by
    refine ⟨law,?_⟩
    simp only [atIndex,depth_rename,Binary.law,Binary.ticket,depth,depth_ex,depth_and]
    omega
  have use := (t.atSlot κ).atSlot U
  simp only [rename,Binary.ticket,Line.rename_ex,Line.rename_and,Line.rename_comp,
    SetArithmetic.three_map] at use
  have c : Hit Γ ((HF.Formula.mem U R).imp ((HF.Formula.mem κ R).imp
      ((ex (rename (three 0 U.succ κ.succ) P)).imp
        (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) P)))))) 4 := use
  exact (((c.ap domain).ap critical).ap request).pad (by decide)

private theorem reflected (s : Regular Γ E R κ l) (pt : Pf Γ (entry E U U) 24)
    (fn : Pf Γ (functional b) 0) (no : Pf Γ ((rename (three b U κ) Orders.boundF).imp .bot) 0) :
    Hit Γ (ex (andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) Orders.badF)))
      (2^238+50) := by
  have src : Pf Γ (rename (three b U κ) Orders.badF) 24 := by
    have size : price (rename (three b U κ) Orders.badF) ≤ K := by
      rw [price,depth_rename]
      decide +kernel
    exact fn.andI no size
  exact applyReflect (P:=Orders.badF) (U:=U) (R:=R) (κ:=κ) (b:=b)
    (by decide +kernel) s.reflect (s.member pt) (s.member s.edge) src

private theorem refuteInDomain (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (src : Pf Γ (.mem a R) 24) (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Pf Γ .bot (2^238+449) := by
  have call : Pf Γ ((HF.Formula.mem a R).imp (image E a)) 2 :=
    (s.domain.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have img : Hit Γ (ex (entry E.succ a.succ 0)) 25 := ⟨ap call src,of_decide_eq_true rfl⟩
  let j := Order.added (entry E.succ a.succ 0) Γ
  have proof := carry j fail
  rw [Line.rename_comp,SetArithmetic.three_map] at proof
  have out := (s.map j).refuteImage (U:=U.succ) (a:=a.succ) (b:=0)
    img.opened.pf (carry j pt) (carry j ds) proof
  exact img.elim (p:=.bot) (done out) (of_decide_eq_true rfl)

theorem bounds (s : Regular Γ E R κ l)
    (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (fn : Pf Γ (functional b) 0) :
    Pf Γ (rename (three b U κ) Orders.boundF) (2^238+600) := by
  let p := HF.Formula.imp (rename (three b U κ) Orders.boundF) .bot
  let Δ := p :: Γ
  have j : Force.extend id Γ Δ := fun _ h => .tail _ (Force.sameContext Γ _ h)
  have bad := (s.map j).reflected (U:=U) (b:=b) (Order.extra p pt) (Order.extra p fn)
    (get List.mem_cons_self)
  let P := andF (.mem 0 R.succ) (rename (three 0 U.succ κ.succ) Orders.badF)
  let e := Order.added P Δ
  have out := (s.map (Force.comp j e)).refuteInDomain (U:=U.succ) (a:=0)
    (carry e (Order.extra p pt)) (carry e (Order.extra p ds)) bad.opened.left.pf bad.opened.right.pf
  have no := bad.elim (p:=.bot) (done out) (of_decide_eq_true rfl)
  apply no.impI.classical.enlarge _ (by decide)
  simp only [p,price,K,depth,depth_rename]
  decide +kernel

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
