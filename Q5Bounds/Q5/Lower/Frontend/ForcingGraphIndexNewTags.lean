import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewRow
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLimit

/-! # Filtering the contribution bound using the recorded graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open Atoms.Equation (Covers flatten makeSet)
open FirstHead (pow powerLaw)
open private FirstHead.makePower from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
open private FirstHead.simplifyAt from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTable
variable {A D F : Fin n}

def tagP (k : Operation) : HF.Formula 3 := reason k 1 2 0

def select (k : Operation) (F U x t : Fin n) :=
  HF.Formula.all (iffF (.mem 0 t.succ) (andF (.mem 0 F.succ) (reason k U.succ x.succ 0)))

theorem selectDepth (k : Operation) (F U x t : Fin n) : depth (select k F U x t) ≤ 100 := by
  have a := reasonDepth k U.succ x.succ 0
  simp only [select,iffF,depth_and,depth]
  omega

theorem chooseTags (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ) (F U x : Fin n) :
    Pf Γ (ex (select k F.succ U.succ x.succ 0)) 6 := by
  have a := PathSeparate.reopen (tagP k) (by decide)
    ((reasonDepth k 1 2 (0 : Fin 3)).trans (by decide)) F (two U x) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at a
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases F (two U x))) : Fin 5 → Fin (n+2)) ∘
      PathSeparate.indices 2 = three 0 U.succ.succ x.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [e,tagP,reasonMap] at a
  exact a

private theorem exactTags (E : Order.EqEnv Γ) (a : Bound k Γ U B A D F)
    (h : Pf Γ (select k F U x t) 0) : Pf Γ (tags k U x t) 784 := by
  let p := reason k U.succ x.succ 0
  have i := Order.added p Γ
  have m := (a.map i).contains (k:=k) (x:=x.succ) (z:=0) (E.map i)
    ⟨get List.mem_cons_self,small (reasonDepth ..)⟩
  have b : Pf Γ (.all (p.imp (.mem 0 F.succ))) 670 :=
    (done m).imp.all (by have := reasonDepth k U.succ x.succ 0; unfold p; simp only [depth]; omega)
  have j := (Hit.mk h (small (selectDepth ..))).fresh.pf
  have u := FirstHead.simplifyAt (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((reasonDepth ..).trans (by decide)) j
    ((Hit.mk b (by have := reasonDepth k U.succ x.succ 0; unfold p; simp only [depth]; omega)).fresh.pf)
  exact (done u).all (small (tagsDepth ..))

def made (k : Operation) (U x : Fin n) := ex (tags k U.succ x.succ 0)

theorem madeDepth (k : Operation) (U x : Fin n) : depth (made k U x) ≤ 256 := by
  rw [made,depth_ex]
  have := tagsDepth k U.succ x.succ 0
  omega

theorem renMade (f : Fin n → Fin m) (U x : Fin n) :
    rename f (made k U x) = made k (f U) (f x) := by
  rw [made,Line.rename_ex,renTags]
  rfl

private theorem boundedTags (E : Order.EqEnv Γ) (a : Bound k Γ U B A D F)
    (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ) (x : Fin n) :
    Pf Γ (made k U x) 844 := by
  refine openOne (e:=796) (chooseTags law F U x)
    (by rw [depth_ex]; have := selectDepth k F.succ U.succ x.succ 0; omega) (madeDepth ..) ?_
  intro Δ i h
  have w := exactTags (x:=x.succ) (t:=0) (E.map i) (a.map i) h
  rw [renMade]
  refine Goal.witness 0 ?_ (small (madeDepth ..))
  rw [renTags]
  exact done w

theorem makeTags (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (pw : Order.closed n powerLaw ∈ Γ) (law : Order.closed n (PathSeparate.sepF (tagP k)) ∈ Γ)
    (U x : Fin n) : Pf Γ (made k U x) 1134 := by
  refine flatten (d:=988) un U (madeDepth ..) ?_
  intro m Δ f i B c
  rw [renMade]
  have p := DecoderArithmetic.Values.closedMap i pw
  refine openOne (e:=940) (FirstHead.makePower p B) (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₁ j a
  rw [renMade]
  by_cases h : k = .check
  · subst k
    have p' := DecoderArithmetic.Values.closedMap j p
    refine openOne (e:=892) (FirstHead.makePower p' 0)
      (of_decide_eq_true rfl) (madeDepth ..) ?_
    intro Δ₂ u b
    rw [renMade]
    refine openOne (e:=844) (FirstHead.makePower (DecoderArithmetic.Values.closedMap u p') 0)
      (of_decide_eq_true rfl) (madeDepth ..) ?_
    intro Δ₃ l t
    rw [renMade]
    let e := comp j (comp u l)
    have bd : Bound .check Δ₃ (f U).succ.succ.succ B.succ.succ.succ 2 1 0 :=
      ⟨Covers.map c e,carry (comp u l) a,carry l b,t⟩
    exact boundedTags (E.map (comp i e)) bd (DecoderArithmetic.Values.closedMap (comp i e) law) _
  refine openOne (e:=892) (makeSet (comp i j _ pair) B.succ 0)
    (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₂ u b
  rw [renMade]
  refine openOne (e:=844) ((un.map (comp i (comp j u))).give 0)
    (of_decide_eq_true rfl) (madeDepth ..) ?_
  intro Δ₃ l t
  rw [renMade]
  let e := comp j (comp u l)
  have bd : Bound k Δ₃ (f U).succ.succ.succ B.succ.succ.succ 2 1 0 := by
    cases k with
    | check => contradiction
    | rank | level => exact ⟨Covers.map c e,carry (comp u l) a,carry l b,t⟩
  exact boundedTags (E.map (comp i e)) bd (DecoderArithmetic.Values.closedMap (comp i e) law) _

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
