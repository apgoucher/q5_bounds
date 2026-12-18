import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTests
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep

/-! # Separation of the two atomic tables at the old level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private GraphKit.Table.testF from Q5Bounds.Q5.Lower.GraphTable
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable

def lookup (φ : HF.Formula 5) (C D p x y : Fin n) := rename (five p x y C D) φ

def facts (φ : HF.Formula 5) (C D w p x y u : Fin n) : HF.Formula n :=
  andF (op p x u) (andF (op u y w) (lookup φ C D p x y))

def test (φ : HF.Formula 5) (C D w : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (facts φ C.succ.succ.succ.succ D.succ.succ.succ.succ
    w.succ.succ.succ.succ 3 2 1 0))))

def describe (φ : HF.Formula 5) (C D L X : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 X.succ) (andF (.mem 0 L.succ) (test φ C.succ D.succ 0)))

theorem renameLookup (f : Fin n → Fin m) :
    rename f (lookup φ C D p x y) = lookup φ (f C) (f D) (f p) (f x) (f y) := by
  rw [lookup,Line.rename_comp,mapFive]
  rfl

theorem renameFacts (f : Fin n → Fin m) :
    rename f (facts φ C D w p x y u) = facts φ (f C) (f D) (f w) (f p) (f x) (f y) (f u) := by
  simp only [facts,Line.rename_and,renameLookup]
  rfl

theorem renameTest (f : Fin n → Fin m) :
    rename f (test φ C D w) = test φ (f C) (f D) (f w) := by
  simp only [test,Line.rename_ex,renameFacts]
  rfl

theorem renameDescribe (f : Fin n → Fin m) :
    rename f (describe φ C D L X) = describe φ (f C) (f D) (f L) (f X) := by
  simp only [describe,iffF,Line.rename_and,rename,renameTest]
  rfl

theorem factsSize (s : depth φ ≤ 86) (C D w p x y u : Fin n) :
    depth (facts φ C D w p x y u) ≤ 120 := by
  have a := Decide.Graph.ordDepth p x u
  have b := Decide.Graph.ordDepth u y w
  simp only [facts,depth_and,lookup,depth_rename]
  omega

theorem testSize (s : depth φ ≤ 86) (C D w : Fin n) : depth (test φ C D w) ≤ 160 := by
  have t := factsSize s C.succ.succ.succ.succ D.succ.succ.succ.succ w.succ.succ.succ.succ 3 2 1 0
  simp only [test,depth_ex]
  omega

theorem describeSize (s : depth φ ≤ 86) (C D L X : Fin n) :
    depth (describe φ C D L X) ≤ 190 := by
  have h := testSize s C.succ D.succ 0
  simp only [describe,iffF,depth_and,depth]
  omega

structure Rows (Γ : List (HF.Formula n)) (φ : HF.Formula 5) (C D L X : Fin n) : Prop where
  small : depth φ ≤ 86
  law : Pf Γ (describe φ C D L X) 0

theorem Rows.map (h : Rows Γ φ C D L X) (i : Force.extend f Γ Δ) :
    Rows Δ φ (f C) (f D) (f L) (f X) :=
  ⟨h.small,by rw [← renameDescribe]; exact carry i h.law⟩

theorem Rows.atRow (h : Rows Γ φ C D L X) (w : Fin n) :
    Hit Γ (iffF (.mem w X) (andF (.mem w L) (test φ C D w))) 2 := by
  have p := Hit.mk h.law ((describeSize h.small ..).trans (by decide))
  unfold describe at p
  have q := p.atSlot w
  simp only [iffF,Line.rename_and,rename,renameTest] at q
  exact q

theorem Rows.subset (h : Rows Γ φ C D L X) : Pf Γ (sub X L) 96 := by
  have i := Order.added (.mem 0 X.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left.pf
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Rows.put (h : Rows Γ φ C D L X) (l : Pf Γ (.mem w L) e)
    (a : Pf Γ (op p x u) d) (b : Pf Γ (op u y w) d)
    (t : Pf Γ (lookup φ C D p x y) d) :
    Pf Γ (.mem w X) (max d e+512) := by
  have g : Goal Γ (facts φ C D w p x y u) (d+48) :=
    ((done a).leftRight ((done b).leftRight (done t))).raise (by omega)
  have r : Goal Γ (test φ C D w) (d+96) := by
    unfold test
    refine Goal.witness (d:=d+84) p ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+60) y ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+48) u ?_
    simp only [renameFacts]
    exact g
  have z := (h.atRow w).right
  exact pad (ap z.pf (((done l).leftRight r) z.assume.size)) (by omega)

theorem withRows (ready : GroundRules.Ready Γ rules) (C D L : Fin n)
    (s : depth φ ≤ 86) {sz : depth (GraphKit.Table.testF φ) ≤ 1000}
    (use : GroundRules.Rule.separate (GraphKit.Table.testF φ) (by decide) sz ∈ rules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X, Rows Δ φ (f C) (f D) (f L) X → Pf Δ .bot d) :
    Pf Γ .bot (d+160) := by
  let P := describe φ C.succ D.succ L.succ 0
  have small : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 190 := describeSize s ..
    rw [depth_ex]; omega
  have t : Pf Γ (ex P) 6 := by
    have h := ready.separate use L (two C D)
    change Pf Γ (rename (Fin.cases L (two C D)) (PathSeparate.schema (test φ 1 2 0))) _ at h
    simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,renameTest] at h
    exact h
  have r := go (Order.added P Γ) 0 ⟨s,get List.mem_cons_self⟩
  exact pad (t.exE (q:=.bot) r (Order.room small) (of_decide_eq_true rfl)) (by omega)

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
