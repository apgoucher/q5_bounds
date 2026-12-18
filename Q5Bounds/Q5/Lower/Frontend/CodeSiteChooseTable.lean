import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHead
import Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # Separation of the recursive comparison table

The table at b is separated from V_b by testing its candidate triples.
Each entry at τ < b is selected by the *existential* history definition
of comparison at τ. This definition is made before any induction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

def components (w τ k x y : Fin n) :=
  andF (ordered τ k w) (andF (ordered x y k) (relationF τ x y))

def chosen (w : Fin n) :=
  telescope n 4 (components (shiftSlots n 4 w) 3 2 1 0)

def spec (g V : Fin n) :=
  HF.Formula.all (iffF (.mem 0 g.succ) (andF (.mem 0 V.succ) (chosen 0)))

def test : HF.Formula 1 := chosen 0

def law := PathSeparate.sepF test

theorem componentsMap (j : Fin n → Fin m) :
    rename j (components w τ k x y) = components (j w) (j τ) (j k) (j x) (j y) := by
  simp only [components,Line.rename_and,renameOrdered,renameRelation]

theorem chosenMap (j : Fin n → Fin m) :
    rename j (chosen w) = chosen (j w) := by
  simp only [chosen,telescope,Line.rename_ex,componentsMap]
  rfl

theorem specMap (j : Fin n → Fin m) : rename j (spec g V) = spec (j g) (j V) := by
  simp only [spec,iffF,Line.rename_and,rename,chosenMap]
  rfl

theorem componentsSize (w τ k x y : Fin n) : depth (components w τ k x y) ≤ 390 := by
  have a := dep_relation τ x y
  have b := Graph.ordDepth τ k w
  have c := Graph.ordDepth x y k
  simp only [components,depth_and]; omega

theorem chosenSize (w : Fin n) : depth (chosen w) ≤ 405 := by
  have a := componentsSize (shiftSlots n 4 w) 3 2 1 0
  simp only [chosen,telescopeDepth]; omega

theorem specSize (g V : Fin n) : depth (spec g V) ≤ 430 := by
  have a := chosenSize (0 : Fin (n+1))
  simp only [spec,iffF,depth_and,depth]; omega

theorem background (h : Background Ω) : Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide))) (by decide) (by decide)

theorem separate (paid : Order.closed n law ∈ Γ) (V : Fin n) :
    Pf Γ (ex (spec 0 V.succ)) 2 := by
  have z := PathSeparate.reopen test (by decide)
    ((chosenSize (0 : Fin 1)).trans (by decide)) V Fin.elim0 paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,
    test,chosenMap] at z
  exact z

theorem atRow (h : Pf Γ (spec g V) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w g) (andF (.mem w V) (chosen w))) 2 := by
  have z := (Hit.mk h (specSize ..)).atSlot w
  simp only [iffF,Line.rename_and,rename,chosenMap] at z
  exact z

theorem found (outer : Pf Γ (ordered τ k w) 0)
    (inner : Pf Γ (ordered x y k) 0) (r : Pf Γ (relationF τ x y) d) :
    Pf Γ (chosen w) (d+96) := by
  have a : Goal Γ (components w τ k x y) (d+48) :=
    ((done outer).leftRight ((done inner).leftRight (done r))).raise (by omega)
  let j : Fin (n+4) → Fin n := Fin.cases y (Fin.cases x (Fin.cases k (Fin.cases τ id)))
  let Q := components (shiftSlots n 4 w) 3 2 1 0
  have u : Pf Γ (rename j Q) (d+48) := by
    unfold Q
    rw [componentsMap]
    exact a (Order.Compose.small (componentsSize ..))
  have z := closeBlock (r:=n) (m:=4) (u:=Q) (f:=j) u
    (fits (Order.Compose.small (chosenSize w)))
  change Pf Γ (rename (j ∘ shiftSlots n 4) (chosen w)) _ at z
  rw [chosenMap] at z
  exact z

theorem put (h : Pf Γ (spec g V) 0) (m : Pf Γ (.mem w V) d)
    (outer : Pf Γ (ordered τ k w) 0)
    (inner : Pf Γ (ordered x y k) 0) (r : Pf Γ (relationF τ x y) 0) :
    Pf Γ (tripleF g τ x y) (d+250) := by
  have k' := (atRow h w).right
  have inTable := ap k'.pf (((done m).leftRight (done (found outer inner r))) k'.assume.size)
  have entry₁ := Graph.entryIntro outer inTable
  have a : Goal Γ (tripleF g τ x y) (d+250) := by
    let P := andF (ordered x.succ y.succ 0) (entry g.succ τ.succ 0)
    apply Goal.raise (d:=max 0 (max 0 (max 26 (max d 96+24)+1)+36)+24+12)
    · refine Goal.witness (P:=P) k ?_
      unfold P
      rw [Line.rename_and,renameOrdered,renameEntry]
      exact (done inner).leftRight (done entry₁)
    · omega
  exact a (Order.Compose.small (dep_triple ..))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
