import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessor

/-! # An absolute bound for the empty-tag pairs of a check row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g x t y z v : Fin n}

open Atoms.Equation (Covers joinIn)
variable {p : Fin n}

def covers (U x : Fin n) := allIn x (ex (entry U.succ.succ 1 0))

theorem includeGraph (un : Pf Γ (join S U) 0) (m : Pf Γ (.mem g S) 24) :
    Pf Γ (sub g U) 67 := by
  have i := Order.added (.mem 0 g.succ) Γ
  have u : Pf _ (join S.succ U.succ) 0 := carry i un
  have b := joinIntro (x:=g.succ) (z:=0) u (carry i m) (get (d:=0) List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem inSource (un : Pf Γ (join S U) 0) (m : Pf Γ (.mem p U) 24) :
    Pf Γ (joinIn S p) 27 := by
  have t : Hit Γ (iffF (.mem p U) (joinIn S p)) 2 :=
    (Hit.mk un (of_decide_eq_true rfl)).atSlot p
  exact (t.left.ap m).pf

theorem renCovers (f : Fin n → Fin m) (U x : Fin n) :
    rename f (covers U x) = covers (f U) (f x) := rfl

open private pairMem from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
variable {A D F : Fin n}

/-- From an entry U(y,v) the four links enter U, its pair, the right
    doubleton, then the output v. -/
theorem subOfEntry (E : Order.EqEnv Γ) (c : Covers Γ U B)
    (r : Hit Γ (entry U y v) 24) : Pf Γ (sub v B) 341 := by
  let P := andF (ordered y.succ v.succ 0) (.mem 0 U.succ)
  let Q := andF (doubleton y.succ.succ.succ y.succ.succ.succ 1)
    (andF (doubleton y.succ.succ.succ v.succ.succ.succ 0) (doubleton 1 0 2))
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := comp (Order.added (ex Q) Δ) (Order.added Q _)
  have k := comp i j
  have t : Hit Δ (ex (ex Q)) 24 := r.opened.left
  have u := t.opened.opened.right
  have p := (E.map k).rightMem u.right.pf
  have m := (E.map k).rightMem u.left.pf
  have h : Pf _ (.mem 2 U.succ.succ.succ) 24 := carry j r.opened.right.pf
  have l := Order.added (.mem 0 v.succ.succ.succ.succ) (Q :: (ex Q :: Δ.map (rename Fin.succ)).map (rename Fin.succ))
  have a := c (comp k l) 3 1 v.succ.succ.succ.succ 0
    (pad (carry l h) (by decide)) (carry l p) (carry l m) (get List.mem_cons_self)
  refine r.elim (e:=293) ?_ (of_decide_eq_true rfl)
  refine t.elim (e:=245) ?_
  refine t.opened.elim (e:=197) ?_
  exact (done a).imp.all

private theorem emptySub (h : Pf Γ (empty y) 24) (B : Fin n) :
    Pf Γ (sub y B) 43 := by
  let p := HF.Formula.mem 0 y.succ
  let q := HF.Formula.mem 0 B.succ
  have bad : Pf (p :: Γ.map (rename Fin.succ)) .bot 27 :=
    (Hit.mk h (of_decide_eq_true rfl)).fresh.start.pf
  have out : Pf (p :: Γ.map (rename Fin.succ)) q 37 :=
    (Order.extra (Force.N q) bad).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  exact (done out).imp.all (of_decide_eq_true rfl)

private theorem inPower (p : Pf Γ (pow B A) 0) (s : Pf Γ (sub v B) 341) :
    Pf Γ (.mem v A) 342 := by
  have t : Hit Γ (iffF (.mem v A) (sub v B)) 2 :=
    (Hit.mk p (of_decide_eq_true rfl)).atSlot v
  exact ap t.right.pf s

structure Bound (Γ : List (HF.Formula n)) (U B A D F : Fin n) : Prop where
  cover : Covers Γ U B
  base : Pf Γ (pow B A) 0
  first : Pf Γ (pow A D) 0
  second : Pf Γ (pow D F) 0

theorem Bound.map (a : Bound Γ U B A D F) (i : Force.extend f Γ Δ) :
    Bound Δ (f U) (f B) (f A) (f D) (f F) :=
  ⟨Covers.map a.cover i,carry i a.base,carry i a.first,carry i a.second⟩

theorem Bound.tag (a : Bound Γ U B A D F) (E : Order.EqEnv Γ)
    (r : Hit Γ (entry U y v) 24) (h : Hit Γ (Graph.tag v z) 24) :
    Pf Γ (.mem z F) 568 := by
  let P := andF (empty 0) (ordered v.succ 0 z.succ)
  have i := Order.added P Γ
  have b := a.map i
  have u := inPower a.base (subOfEntry E a.cover r)
  have t := inPower (v:=0) b.base (pad (emptySub h.opened.left.pf B.succ) (by decide))
  have k := pairMem (x:=v.succ) (y:=0) (z:=z.succ) (E.map i) b.first b.second
    h.opened.right (carry i u) t
  exact h.elim (e:=520) (done k) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
