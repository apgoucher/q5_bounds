import Q5Bounds.Q5.Lower.Frontend.LogicCost
import Q5Bounds.Q5.Lower.GraphBundle

/-! Project graph tests from the *same* tuple of cutoff and graph
witnesses. Asking for a test is indexed by its position in the list.
The branch height charge is linear in the distance to the test. -/
namespace Q5Bounds.Frontend.Proof
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (Test bundle)
variable {Γ : Assumptions GraphSetup.names} {ts : List Test}

def initialFacts (d : Proof Γ (bundle ts)) : Proof Γ GraphKit.initial := by
  induction ts with
  | nil => exact d
  | cons t ts ih => exact ih d.right

def testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    Proof Γ (ts.get i).statement := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    refine Fin.cases d.left (fun j => ih d.right j) i

@[simp] theorem height_initialFacts (d : Proof Γ (bundle ts)) :
    d.initialFacts.height = d.height + ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (initialFacts (ts := ts) d.right).height = _
    erw [ih,height_right,List.length_cons]
    exact Nat.add_right_comm _ 1 _ |>.trans (Nat.add_assoc ..)

theorem height_testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    (d.testAt i).height = d.height + i.val + 1 := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases i using Fin.cases with
    | zero => exact height_left (p := t.statement) (q := bundle ts) d
    | succ j =>
      change (testAt (ts := ts) d.right j).height = d.height + (j.val + 1) + 1
      erw [ih,height_right]
      exact congrArg (· + 1) ((Nat.add_right_comm _ 1 _).trans (Nat.add_assoc ..))

private theorem projectRight {p q : Form GraphSetup.names} (d : Proof Γ (p.conj q)) :
    max d.right.rank (formulaRank q + 2) ≤ max d.rank (formulaRank (p.conj q) + 2) := by
  simp only [rank_right,formulaRank]
  omega

private theorem projectLeft {p q : Form GraphSetup.names} (d : Proof Γ (p.conj q)) :
    d.left.rank ≤ max d.rank (formulaRank (p.conj q) + 2) := by
  simp only [rank_left,formulaRank]
  omega

theorem rank_initialFacts (d : Proof Γ (bundle ts)) :
    d.initialFacts.rank ≤ max d.rank (formulaRank (bundle ts) + 2) := by
  induction ts with
  | nil => exact Nat.le_max_left _ _
  | cons t ts ih =>
    change (initialFacts (ts := ts) d.right).rank ≤ _
    refine (ih d.right).trans ?_
    exact projectRight (p := t.statement) (q := bundle ts) d

theorem rank_testAt (d : Proof Γ (bundle ts)) (i : Fin ts.length) :
    (d.testAt i).rank ≤ max d.rank (formulaRank (bundle ts) + 2) := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons t ts ih =>
    cases i using Fin.cases with
    | zero =>
      change (left (p := t.statement) (q := bundle ts) d).rank ≤ _
      exact projectLeft (p := t.statement) (q := bundle ts) d
    | succ j =>
      change (testAt (ts := ts) d.right j).rank ≤ _
      refine (ih d.right j).trans ?_
      exact projectRight (p := t.statement) (q := bundle ts) d

end Q5Bounds.Frontend.Proof
