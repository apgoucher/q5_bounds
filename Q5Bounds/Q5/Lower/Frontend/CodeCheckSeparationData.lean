import Q5Bounds.Q5.Lower.Frontend.CodeDecideGraph
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation

/-! # Four filters for the check graph

The raw Separation lemma takes a predicate with slots (candidate,B,C,_,_).
Its closure adds a separate slot A for the bounding set. To obtain the
following sets, specialize the five universally quantified slots as follows.

* D uses (W,W,L,L,L). Keep x if x ⊆ W, x has a check in L, and checks
  are unique both at x and at each member of x.
* S₀ uses (L,W,W,W,W). Keep y if y checks some member of W.
* G₀ uses (M,W,L,L,L). Keep p if p codes (x,y) with x ∈ W, y ∈ L and
  y checking x.
* U uses (L,S₀,S₀,S₀,S₀). Keep p if p is the tag of a member of S₀.

These are predicates of depths 64, 55, 63 and 31. Adjoining membership
in A adds three levels. The two implications, their conjunction, a
universal and an existential add eight more. The open Separation formula
therefore fits the depth limit 110 of the five-slot specialization rule.
No closure properties of the given bounds are needed to form the sets.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

def included (x W : Fin n) : HF.Formula n := .all (.imp (.mem 0 x.succ) (.mem 0 W.succ))

def hasCheck (L x : Fin n) := ex (andF (.mem 0 L.succ) (checkAt 0 x.succ))

def uniqueAt (x : Fin n) : HF.Formula n :=
  .all (.all (.imp (checkAt 1 x.succ.succ) (.imp (checkAt 0 x.succ.succ) (.eq 1 0))))

def uniqueBelow (x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (uniqueAt 0))

def domain (W L x : Fin n) :=
  andF (included x W) (andF (hasCheck L x) (andF (uniqueAt x) (uniqueBelow x)))

def value (W y : Fin n) := childAt y W

def pairAt (L x p : Fin n) :=
  ex (andF (.mem 0 L.succ) (andF (checkAt 0 x.succ) (ordered x.succ 0 p.succ)))

def graph (W L p : Fin n) :=
  ex (andF (.mem 0 W.succ) (pairAt L.succ 0 p.succ))

def tagged (S p : Fin n) := ex (andF (.mem 0 S.succ) (Graph.tag 0 p.succ))

inductive Filter where
  | domain | values | graph | tags

def test (k : Filter) (B C x : Fin n) : HF.Formula n :=
  match k with
  | .domain => domain B C x
  | .values => value B x
  | .graph => graph B C x
  | .tags => tagged B x

def selected (k : Filter) (A B C x : Fin n) := andF (.mem x A) (test k B C x)

def point (k : Filter) (A B C H x : Fin n) :=
  andF ((HF.Formula.mem x H).imp (selected k A B C x))
    ((selected k A B C x).imp (.mem x H))

def describe (k : Filter) (A B C H : Fin n) :=
  HF.Formula.all (point k A.succ B.succ C.succ H.succ 0)

def separate (k : Filter) (A B C : Fin n) :=
  ex (describe k A.succ B.succ C.succ 0)

def predicate (k : Filter) : HF.Formula 5 := test k 1 2 0

def sentence (k : Filter) := RawSeparate.sepF (predicate k)

theorem checkHeight (y x : Fin n) : depth (checkAt y x) = 49 := by
  have h := depth_rename (two y x) (checkAt 0 1)
  rw [renCheck] at h
  refine h.trans ?_
  rw [Graph.checkEq]
  decide +kernel

theorem orderedHeight (x y p : Fin n) : depth (ordered x y p) = 19 := by
  have h := depth_rename (three x y p) (ordered 0 1 2)
  rw [Graph.orderedEq] at h
  exact h.trans (by decide +kernel)

theorem tagHeight (y p : Fin n) : depth (Graph.tag y p) = 25 := by
  rw [Graph.tag,depth_ex,depth_and,orderedHeight]
  rfl

theorem uniqueDepth (x : Fin n) : depth (uniqueAt x) = 53 := by
  simp only [uniqueAt,depth,checkHeight]
  rfl

theorem domainDepth (W L x : Fin n) : depth (domain W L x) = 64 := by
  simp only [domain,depth_and,included,hasCheck,uniqueBelow,uniqueDepth,depth_ex,depth,checkHeight]
  rfl

theorem valueDepth (W y : Fin n) : depth (value W y) = 55 := by
  rw [value,childAt,depth_ex,depth_and,checkHeight,depth]
  rfl

theorem graphDepth (W L p : Fin n) : depth (graph W L p) = 63 := by
  simp only [graph,pairAt,depth_ex,depth_and,depth,checkHeight,orderedHeight]
  rfl

theorem taggedDepth (S p : Fin n) : depth (tagged S p) = 31 := by
  rw [tagged,depth_ex,depth_and,tagHeight,depth]
  rfl

theorem testDepth (k : Filter) (B C x : Fin n) : depth (test k B C x) ≤ 64 := by
  cases k <;> simp only [test,domainDepth,valueDepth,graphDepth,taggedDepth] <;> decide

theorem selectedDepth (k : Filter) (A B C x : Fin n) : depth (selected k A B C x) ≤ 67 := by
  have h := testDepth k B C x
  rw [selected,depth_and,depth]; omega

theorem pointDepth (k : Filter) (A B C H x : Fin n) : depth (point k A B C H x) ≤ 71 := by
  have h := selectedDepth k A B C x
  simp only [point,depth_and,depth]; omega

theorem descDepth (k : Filter) (A B C H : Fin n) : depth (describe k A B C H) ≤ 72 := by
  rw [describe,depth]
  exact Nat.succ_le_succ (pointDepth ..)

theorem sepDepth (k : Filter) (A B C : Fin n) : depth (separate k A B C) ≤ 75 := by
  rw [separate,depth_ex]
  exact Nat.add_le_add_right (descDepth ..) 3

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
