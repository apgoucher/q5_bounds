import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSpec
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionEligible

/-! # The ground filter for the power name

At a fixed regular stage J, take the empty tags whose child is
live and whose activations are all activations in u. No candidate
for a subset of u occurs among the parameters of Separation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def coverAt (w : Site n) (b u : Fin n) : HF.Formula n :=
  let W := (w.map Fin.succ).map Fin.succ
  .all (.all (.imp (Force.valid W 1) (.imp (Atoms.EqLogic.active W 1 0 b.succ.succ)
    (Atoms.EqLogic.active W 1 0 u.succ.succ))))

def test (w : Site n) (u r : Fin n) : HF.Formula n :=
  ex (andF (Graph.tag 0 r.succ) (andF (named (w.map Fin.succ) 0)
    (coverAt (w.map Fin.succ) 0 u.succ)))

def description (w : Site n) (u J z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 J.succ) (test (w.map Fin.succ) u.succ 0)))

theorem coverSize (w : Site n) (b u : Fin n) : depth (coverAt w b u) ≤ 90 := by
  have a := activeDepth ((w.map Fin.succ).map Fin.succ) 1 0 b.succ.succ
  have c := activeDepth ((w.map Fin.succ).map Fin.succ) 1 0 u.succ.succ
  simp only [coverAt,Force.valid,depth]; omega

theorem testSize (w : Site n) (u r : Fin n) : depth (test w u r) ≤ 110 := by
  have c := coverSize (w.map Fin.succ) 0 u.succ
  have a := CheckSeparation.tagHeight (0 : Fin (n+1)) r.succ
  simp only [test,depth_ex,depth_and,named,depth]; omega

theorem descriptionSize (w : Site n) (u J z : Fin n) : depth (description w u J z) ≤ 140 := by
  have b := testSize (w.map Fin.succ) u.succ 0
  simp only [description,iffF,depth_and,depth]; omega

theorem testMap (f : Fin n → Fin m) :
    rename f (test w u r) = test (w.map f) (f u) (f r) := rfl

theorem coverMap (f : Fin n → Fin m) :
    rename f (coverAt w b u) = coverAt (w.map f) (f b) (f u) := rfl

def filterTest := test (n:=5) ⟨2,3,4⟩ 1 0

def rule := GroundRules.Rule.separate (n:=4) filterTest (by decide)
  ((testSize ..).trans (by decide))

structure Filtered (Γ : List (HF.Formula n)) (w : Site n) (u J z : Fin n) : Prop where
  law : Pf Γ (description w u J z) 0

theorem Filtered.map (h : Filtered Γ w u J z) (i : Force.extend f Γ Δ) :
    Filtered Δ (w.map f) (f u) (f J) (f z) := ⟨carry i h.law⟩

def plan : BoundedName.Test 4 :=
  ⟨filterTest,by decide,(testSize ..).trans (by decide)⟩

def powerSlots (w : Site n) (u : Fin n) : Fin 4 → Fin n := Fin.cases u (three w.carrier w.order w.names)

theorem asFilter (w : Site n) (u : Fin n) (f : Fin n → Fin m) {J z : Fin m}
    (a : BoundedName.Table Δ plan (f ∘ powerSlots w u) J z) :
    Filtered Δ (w.map f) (f u) J z := by
  have t := a.law
  simp only [BoundedName.describe,BoundedName.Test.atRow,plan,filterTest,testMap] at t
  exact ⟨t⟩

theorem Filtered.table (h : Filtered Γ w u J z) :
    BoundedName.Table Γ plan (powerSlots w u) J z := by
  constructor
  simp only [BoundedName.describe,BoundedName.Test.atRow,plan,filterTest,testMap]
  exact h.law

theorem Filtered.atRow (h : Filtered Γ w u J z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r J) (test w u r))) 2 := by
  have v := h.table.atRow r
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at v
  exact v

theorem Filtered.selected (h : Filtered Γ w u J z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w u r) 51 :=
  ((h.atRow r).left.ap l).right

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem Filtered.live (h : Filtered Γ w u J z) (E : Order.EqEnv Γ) : Live.Rows Γ w z := by
  apply h.table.live
  intro m Δ f i y c r o selected
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at selected
  have g : Hit Δ (test (w.map f) (f u) r) 51 := selected
  unfold test at g
  have l := opening g
  have ord := carry l o
  rw [Graph.orderedEq] at ord
  have x := g.opened
  have t := Family.readTag (E.map (comp i l)) (f w.carrier).succ
    (pad x.right.left.pf (by decide)) x.left.pf ord
  exact pad (g.elim (p:=Family.entryClauses (f w.carrier) (f w.names) y c)
    (e:=720) (done t) (of_decide_eq_true rfl)) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
