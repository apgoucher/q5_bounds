import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup

/-! # The bounded set of candidate rows for Union

Select a row ⟨z,{s}⟩ exactly when z is a name and one condition s
activates both links from u to z through the same intermediate v.
The bounding set A can be chosen independently of later extensions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

def parts (w : Site n) (u r z c s v : Fin n) : HF.Formula n :=
  andF (andF (op z c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (named w z))
      (andF (Atoms.EqLogic.active w s v u) (Atoms.EqLogic.active w s z v)))

def test (w : Site n) (u r : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (parts ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    u.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0))))

def describe (w : Site n) (u A Z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 Z.succ) (andF (.mem 0 A.succ) (test (w.map Fin.succ) u.succ 0)))

theorem renameParts (f : Fin n → Fin m) :
    rename f (parts w u r z c s v) =
      parts (w.map f) (f u) (f r) (f z) (f c) (f s) (f v) := rfl

theorem renameTest (f : Fin n → Fin m) :
    rename f (test w u r) = test (w.map f) (f u) (f r) := rfl

theorem renameDescribe (f : Fin n → Fin m) :
    rename f (describe w u A Z) = describe (w.map f) (f u) (f A) (f Z) := rfl

theorem partsSize (w : Site n) (u r z c s v : Fin n) :
    depth (parts w u r z c s v) ≤ 120 := by
  have a := activeDepth w s v u
  have b := activeDepth w s z v
  have o := Decide.Graph.ordDepth z c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [parts,depth_and,named,Force.valid,depth]
  omega

theorem testSize (w : Site n) (u r : Fin n) : depth (test w u r) ≤ 160 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex,depth_ex]
  have h := partsSize ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    u.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0
  omega

theorem describeSize (w : Site n) (u A Z : Fin n) :
    depth (describe w u A Z) ≤ 190 := by
  have h := testSize (w.map Fin.succ) u.succ 0
  simp only [describe,iffF,depth_and,depth]
  omega

def filterTest := test (n:=5) ⟨2,3,4⟩ 1 0

def rule := GroundRules.Rule.separate (n:=4) filterTest (by decide)
  ((testSize ..).trans (by decide))

def rules := [rule]

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (u A Z : Fin n) : Prop where
  law : Pf Γ (describe w u A Z) 0

theorem Rows.map (h : Rows Γ w u A Z) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f u) (f A) (f Z) :=
  ⟨by rw [← renameDescribe]; exact carry i h.law⟩

theorem Rows.atRow (h : Rows Γ w u A Z) (r : Fin n) :
    Hit Γ (iffF (.mem r Z) (andF (.mem r A) (test w u r))) 2 := by
  have p := Hit.mk h.law ((describeSize ..).trans (by decide))
  unfold describe at p
  exact p.atSlot r

theorem Rows.bound (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) :
    Pf Γ (.mem r A) (e+128) :=
  pad (((h.atRow r).left.ap l).left.pf) (by omega)

theorem Rows.sub (h : Rows Γ w u A Z) : Pf Γ (sub Z A) 512 := by
  have i := Order.added (.mem 0 Z.succ) Γ
  have t := (h.map i).bound (r:=0) (e:=0) (get List.mem_cons_self)
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Rows.selected (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) :
    Hit Γ (test w u r) (e+128) :=
  ((h.atRow r).left.ap l).right.pad (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
