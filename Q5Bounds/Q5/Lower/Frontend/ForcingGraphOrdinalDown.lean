import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
import Q5Bounds.Q5.Lower.Frontend.CodeNumberCases
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround

/-! # Transitivity of internal numbers

The transitive members of any inductive seed form another inductive set.
Applying the defining universal property of a number to this subset gives
transitivity, without any induction on an external numeral.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Theory (transitiveFormula)
open Force (Pf K get ap pad carry N)
open SetArithmetic (rename)
open Decide.NumberCases (induct baseAt nextAt closedAt)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z t X Y : Fin n}

private theorem throughStep (E : EqEnv Γ) (s : Pf Γ (successor x z) 24)
    (tr : Pf Γ (transitiveFormula x) 80)
    (m : Pf Γ (.mem y z) 0) (k : Pf Γ (.mem t y) 0) :
    Pf Γ (.mem t z) 200 := by
  have v : Pf Γ (Decide.Graph.adjoin x x z) 24 := s
  have split := (Decide.Graph.atAdjoin v y).left.ap m
  have first : Pf (.mem y x :: Γ) (.mem t x) 86 := by
    let H := HF.Formula.mem y x
    have l := (Hit.mk (Order.extra H tr) (of_decide_eq_true rfl)).atSlot y
    exact (((l.ap (get (d:=0) List.mem_cons_self)).atSlot t).ap (Order.extra H k)).pf
  have second : Pf (.eq y x :: Γ) (.mem t x) 13 := by
    let H := HF.Formula.eq y x
    let D := E.push H
    exact ap (D.mem (D.refl t) (get (d:=0) List.mem_cons_self)) (Order.extra H k)
  exact pad (Decide.Graph.oldMember v (Decide.Graph.casesOr split
    (of_decide_eq_true rfl) first second)) (by decide)

private theorem stepTrans (E : EqEnv Γ) (s : Pf Γ (successor x z) 24)
    (tr : Pf Γ (transitiveFormula x) 80) : Pf Γ (transitiveFormula z) 256 := by
  let Δ := HF.Formula.mem 0 z.succ :: Γ.map (rename Fin.succ)
  let Θ := HF.Formula.mem (0 : Fin (n+2)) 1 :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have j : Force.extend Fin.succ Δ Θ := Order.added _ _
  have v : Pf Θ (.mem 1 z.succ.succ) 0 := carry j (get (Γ:=Δ) List.mem_cons_self)
  have r := throughStep (x:=x.succ.succ) (z:=z.succ.succ) (y:=1) (t:=0) (E.map (Force.comp i j))
    (carry (Force.comp i j) s) (carry (Force.comp i j) tr) v (get List.mem_cons_self)
  exact r.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private def pick (X Y : Fin n) :=
  let q := andF (.mem 0 X.succ) (transitiveFormula 0)
  HF.Formula.all (andF ((HF.Formula.mem 0 Y.succ).imp q) (q.imp (.mem 0 Y.succ)))

private theorem readPick (c : Pf Γ (pick X Y) 0) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x Y).imp (andF (.mem x X) (transitiveFormula x))) 26 ∧
    Pf Γ ((andF (.mem x X) (transitiveFormula x)).imp (.mem x Y)) 26 := by
  have l := (Hit.mk c (of_decide_eq_true rfl)).atSlot x
  exact ⟨l.left.pf,l.right.pf⟩

private theorem keepZero (c : Pf Γ (pick X Y) 0) (u : Pf Γ (baseAt X) 24) :
    Pf Γ (baseAt Y) 480 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := t.left (of_decide_eq_true rfl)
  have m := t.right (of_decide_eq_true rfl)
  have tr : Pf (P :: Γ.map (rename Fin.succ)) (transitiveFormula 0) 128 := by
    let Δ := HF.Formula.mem (0 : Fin (n+2)) 1 :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
    have r : Pf Δ (N (.mem 0 1)) 26 := e.fresh.weaken (fun _ h => .tail _ h)
      |>.enlarge (of_decide_eq_true rfl) le_rfl
    let B := HF.Formula.all ((HF.Formula.mem (0 : Fin (n+3)) 1).imp (.mem 0 2))
    have bad := ap r (get (d:=0) List.mem_cons_self)
    exact (Order.extra (N B) bad).impI.classical.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  have co : Pf (P :: Γ.map (rename Fin.succ)) (pick X.succ Y.succ) 0 := carry i c
  have k := ap (readPick co 0).2 (m.andI tr (of_decide_eq_true rfl))
  have a := e.andI k (of_decide_eq_true rfl)
  exact pad (u.exE (q:=baseAt Y) (a.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem keepStep (E : EqEnv Γ) (c : Pf Γ (pick X Y) 0)
    (u : Pf Γ (closedAt X) 24) (m : Pf Γ (.mem x Y) 0) :
    Pf Γ (nextAt Y x) 512 := by
  have k := ap (readPick c x).1 m
  have r : Pf Γ ((HF.Formula.mem x X).imp (nextAt X x)) 26 :=
    (u.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have old := ap r (k.left (of_decide_eq_true rfl))
  let P := andF (successor x.succ 0) (HF.Formula.mem 0 X.succ)
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have b : Pf D P 0 := get List.mem_cons_self
  have a := b.left (of_decide_eq_true rfl)
  have v := b.right (of_decide_eq_true rfl)
  have tr : Pf D (transitiveFormula x.succ) 80 :=
    pad (carry i (k.right (of_decide_eq_true rfl))) (by decide)
  have co : Pf D (pick X.succ Y.succ) 0 := carry i c
  have l := ap (readPick co 0).2 (v.andI (stepTrans (E.map i) a tr) (of_decide_eq_true rfl))
  have z := a.andI l (of_decide_eq_true rfl)
  exact pad (old.exE (q:=nextAt Y x) (z.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem preserve (E : EqEnv Γ) (c : Pf Γ (pick X Y) 0)
    (u : Pf Γ (induct X) 0) : Pf Γ (induct Y) 600 := by
  have z := keepZero c (u.left (of_decide_eq_true rfl))
  let p := HF.Formula.mem 0 Y.succ
  let D := p :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have co : Pf D (pick X.succ Y.succ) 0 := carry i c
  have old : Pf D (closedAt X.succ) 24 := carry i (u.right (of_decide_eq_true rfl))
  have t := keepStep (x:=0) (E.map i) co old (get List.mem_cons_self)
  have v : Pf Γ (closedAt Y) 518 :=
    t.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (z.andI v (of_decide_eq_true rfl)) (by decide)

private theorem usingSeed (S : Inputs Γ)
    (s : Order.closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (i : Pf Γ (induct X) 0) (num : Pf Γ (number x) 0) :
    Pf Γ (transitiveFormula x) 800 := by
  let P := pick X.succ 0
  let D := P :: Γ.map (rename Fin.succ)
  have e := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have c : Pf D P 0 := get List.mem_cons_self
  have good := preserve (X:=X.succ) (Y:=0) (S.equality.map e) c (carry e i)
  have q : Pf D (number x.succ) 0 := carry e num
  have p : Pf D ((induct 0).imp (.mem x.succ 0)) 2 :=
    (q.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have v := (ap (readPick (X:=X.succ) (Y:=0) c x.succ).1 (ap p good)).right (of_decide_eq_true rfl)
  have sep : Pf Γ (ex P) 2 :=
    Foundation.reopenAt (p:=PathSeparate.schema (transitiveFormula (0 : Fin 1)))
      (fun _ => X) (of_decide_eq_true rfl) s
  exact pad (sep.exE (q:=transitiveFormula x) v (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem transNumber (S : Inputs Γ)
    (s : Order.closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (h : Pf Γ Decide.NumberCases.seed 0) (num : Pf Γ (number x) 0) :
    Pf Γ (transitiveFormula x) (2^220) := by
  let P := induct (0 : Fin (n+1))
  have e := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have l := usingSeed (X:=0) (x:=x.succ) (S.map e) (e _ s) (get List.mem_cons_self) (carry e num)
  exact pad (h.exE (q:=transitiveFormula x) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
