import Q5Bounds.Q5.Lower.Frontend.CodeCheckEmptyBase
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessor
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRank

/-! # Closing the separated domain of checks under successors -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open CheckSeparation
open Order.Compose (Goal Hit done)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W L D κ : Fin n}

namespace Family
attribute [local irreducible] checkAt

private theorem hasDepth (L x : Fin n) : depth (hasCheck L x) ≤ 430 := by
  rw [hasCheck,depth_ex,depth_and,depth,checkHeight]; decide

private theorem afterTag (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (m : Pf Γ (.mem y L) 24) (check : Pf Γ (checkAt y x) 24)
    (step : Pf Γ (successor x a) 24) (tag : Pf Γ (Graph.tag y t) 24) :
    Pf Γ (hasCheck L a) (2^121) := by
  let P := Graph.adjoin y.succ t.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have e := Graph.adjoinExists k.nums.eq k.pair k.unions y t
  have l := k.map i
  have A := F.map i
  have u : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have g := carry i tag
  rw [Graph.tagMap] at g
  have lev := CheckRank.adjoinIn A.ground A.reg A.lev (carry i m) g u
  have name := Graph.successorCheck l.nums l.pair l.unions (carryCheck i check)
    (a:=a.succ) (carrySucc i step) g u
  have cap := hasDepth L a
  rw [hasCheck,depth_ex] at cap
  have b := lev.andI name (by unfold price K; omega)
  exact pad (e.exE (q:=hasCheck L a)
    (b.exFresh ((Nat.le_add_right _ 64).trans (Order.room (hasDepth L a))))
    (of_decide_eq_true rfl) (Order.room (hasDepth ..))) (by decide)

private theorem stepName (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (m : Pf Γ (.mem y L) 24) (check : Pf Γ (checkAt y x) 24)
    (step : Pf Γ (successor x a) 24) : Pf Γ (hasCheck L a) (2^122) := by
  have e := Graph.tagExists k.nums k.pair y
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=Graph.tag y.succ 0)
  have b := afterTag (t:=0) (k.map i) (F.map i) (carry i m)
    (carryCheck i check) (carrySucc i step) (get List.mem_cons_self)
  apply pad (e.exE (q:=hasCheck L a) (e:=2^121) ?_ (of_decide_eq_true rfl)
    (Order.room (hasDepth ..))) (by decide)
  rw [renHasCheck]
  exact b

theorem advance (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (cx : Pf Γ (hasCheck L x) 120) (step : Pf Γ (successor x a) 24) :
    Pf Γ (hasCheck L a) (2^220) := by
  let P := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have u := (Hit.mk cx (hasDepth L x)).opened
  have b := stepName (y:=0) (k.map i) (F.map i) u.left.pf u.right.pf (carrySucc i step)
  apply pad (cx.exE (q:=hasCheck L a) (e:=2^122) ?_ (Order.room (hasDepth ..))
    (Order.room (hasDepth ..))) (by decide)
  rw [renHasCheck]
  exact b

private theorem extendMember (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0)
    (xD : Pf Γ (.mem x D) 0) (step : Pf Γ (successor x a) 24) :
    Pf Γ (.mem a D) (2^243+203) := by
  have xw := takeBound u xD
  have nx := pad (ap (testNumber h x).1 xw) (by decide : _ ≤ 512)
  have na := k.nums.isSuccNumber nx step
  have cx := checkInLevel (W:=W) (L:=L) (x:=x) (d:=51) (takeTest u xD)
  have ca := advance k F (pad cx (by decide)) step
  have i := addContext Γ (number a)
  have v := (k.map i).member (x:=a) (Order.extra _ h) (get List.mem_cons_self)
    (Order.extra _ ca) (Order.extra _ u)
  exact (na.cut v).enlarge (max_le (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
    (by decide)

private theorem nextMember (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0)
    (xD : Pf Γ (.mem x D) 0) :
    Pf Γ (NumberCases.nextAt D x) (2^243+287) := by
  have nx := ap (testNumber h x).1 (takeBound u xD)
  have e := NumberCases.obtainSucc k.nums.seed (pad nx (by decide))
  let P := successor x.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have v := extendMember (k.map i) (F.map i) (carryNumbers i h) (carryDescription i u)
    (x:=x.succ) (a:=0) (carry i xD) p
  have a := p.andI v (of_decide_eq_true rfl)
  exact e.exE (a.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

theorem inductiveDomain (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (u : Pf Γ (describe .domain W W L D) 0) :
    Pf Γ (NumberCases.induct D) (2^243+536) := by
  have b := CheckEmpty.base k F h u
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=HF.Formula.mem 0 D.succ)
  have a := nextMember (x:=0) (k.map i) (F.map i) (carryNumbers i h)
    (carryDescription i u) (get List.mem_cons_self)
  have s : Pf Γ (NumberCases.closedAt D) (2^243+293) :=
    a.impI.allI.enlarge
      (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) le_rfl
  exact b.andI s (of_decide_eq_true rfl)

/-- No uniqueness or bounded graph hypothesis remains after this induction. -/
theorem coverage {Ω : List (HF.Formula 1)} (k : Laws Γ) (F : CheckRank.Frame Γ κ L)
    (h : Pf Γ (numbers W) 48) (s : Inputs Ω) (c : Atoms.Equation.Closed Γ Ω) :
    Pf Γ (covered W L) (2^243+2^225) := by
  let P := describe .domain W.succ W.succ L.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have a := inductiveDomain (D:=0) (k.map i) (F.map i) (carryNumbers i h)
    (get List.mem_cons_self)
  exact pad (s.coverage c a) (by decide)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end
