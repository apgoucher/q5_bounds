import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # The empty ordinal and successor below a larger ordinal

Every member of i+1 is i or a member of i. Thus i+1 is transitive,
and if i belongs to a then every member of i+1 belongs to a. The
latter property excludes a ∈ i+1 by irreflexivity of a. Comparison
gives the required strict inequality unless i+1 = a.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad N carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Decide.Graph (atAdjoin casesOr)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y i j a : Fin n}

private theorem inside (E : EqEnv Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0)
    (m : Pf Γ (.mem x j) 0) : Pf Γ (.mem x a) 50 := by
  let P := HF.Formula.mem x i
  let Q := HF.Formula.eq x i
  have h := (atAdjoin (g:=i) (p:=i) (h:=j) s x).left.ap m
  have l := trans (x:=x) (extra P o) (extra P u) (get (d:=0) List.mem_cons_self)
  have F := E.push Q
  have r := ap (F.mem (F.symm (get (u:=Q) (d:=0) List.mem_cons_self)) (F.refl a)) (extra Q u)
  exact casesOr h (of_decide_eq_true rfl) l r

private theorem down (E : EqEnv Γ) (o : Pf Γ (ordinalFormula i) 104)
    (s : Pf Γ (successor i j) 0)
    (m : Pf Γ (.mem x j) 0) (k : Pf Γ (.mem y x) 0) : Pf Γ (.mem y j) 181 := by
  let P := HF.Formula.mem x i
  let Q := HF.Formula.eq x i
  have h := (atAdjoin (g:=i) (p:=i) (h:=j) s x).left.ap m
  have l := trans (t:=x) (extra P o) (get (d:=0) List.mem_cons_self) (extra P k)
  have F := E.push Q
  have r := ap (F.mem (F.refl y) (get (u:=Q) (d:=0) List.mem_cons_self)) (extra Q k)
  have yi := casesOr h (of_decide_eq_true rfl) l r
  exact Decide.Graph.oldMember (g:=i) (p:=i) (h:=j) s yi

private theorem nextOrdinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0) :
    Pf Γ (ordinalFormula j) 512 := by
  let P := HF.Formula.mem 0 j.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have h := added P Γ
  have k := added B (P :: Γ.map (rename Fin.succ))
  have f := comp h k
  have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have r := inside (x:=0) (j:=j.succ) (i:=i.succ) (a:=a.succ)
    (E.map h) (carry h o) (carry h u) (carry h s) m
  have l := ((Hit.mk (carry h o) (small (ordDepth a.succ))).right.atSlot 0).ap r
  have sm := down (i:=i.succ.succ) (j:=j.succ.succ) (x:=1) (y:=0) (E.map f)
    (carry f (ordinalDown o u)) (carry f s) (carry k m) (get List.mem_cons_self)
  have q : Goal Γ (transitiveFormula j) 193 := (done sm).imp.all.imp.all
  exact pad (q.leftRight (done l.pf).imp.all (small (ordDepth j))) (by decide)

private theorem emptyOrdinal (s : Pf Γ (empty j) 0) :
    Pf Γ (ordinalFormula j) 512 := by
  let P := HF.Formula.mem 0 j.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have h := (Hit.mk s (of_decide_eq_true rfl)).fresh.start
  have vacuous (q : HF.Formula (n+1)) (sz : GraphKit.depth q ≤ 430) :
      Pf Δ q 20 := by
    exact (extra (N q) h.pf).impI.classical.enlarge (by simp only [price,GraphKit.depth,Force.K]; omega) (by decide)
  have t : Goal Γ (transitiveFormula j) 26 :=
    (done (vacuous (sub 0 j.succ) (of_decide_eq_true rfl))).imp.all
  have u := vacuous (transitiveFormula 0) (of_decide_eq_true rfl)
  exact pad (t.leftRight (done u).imp.all (small (ordDepth j))) (by decide)

private theorem less (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (u : Pf Γ (ordinalFormula j) 512) (excluded : Pf Γ (N (.mem a j)) (2^110+60))
    (h : Pf Γ (N (.eq j a)) 0) : Pf Γ (.mem j a) (2^111) := by
  let P := N (HF.Formula.mem j a)
  have k := e.compare u (pad o (by decide))
  have r := ap (ap (extra P k) (get (d:=0) List.mem_cons_self)) (extra P excluded)
  exact (ap (extra P h) r).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem base (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (s : Pf Γ (empty j) 0) (h : Pf Γ (N (.eq j a)) 0) :
    Pf Γ (.mem j a) (2^111) :=
  less e o (emptyOrdinal s)
    (pad ((Hit.mk s (of_decide_eq_true rfl)).atSlot a).pf (by decide)) h

theorem step (e : Inputs Γ) (o : Pf Γ (ordinalFormula a) 0)
    (x : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0)
    (h : Pf Γ (N (.eq j a)) 0) : Pf Γ (.mem j a) (2^111) := by
  let P := HF.Formula.mem a j
  have u := inside (x:=a) (e.equality.push P) (extra P o) (extra P x)
    (extra P s) (get List.mem_cons_self)
  have bad := ap (extra P (e.irr (pad o (by decide)))) u
  exact less e o (nextOrdinal e.equality o x s)
    (pad ((done bad).imp (of_decide_eq_true rfl)) (by decide)) h

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
