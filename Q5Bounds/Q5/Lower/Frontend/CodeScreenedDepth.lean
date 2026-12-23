import Q5Bounds.Q5.Lower.Frontend.CodeScreened
import Q5Bounds.Q5.Lower.Two.Theory

/-! # Depth of the numerical screening test in set theory

Count the test tree and the sizes of its arithmetic expressions
before compiling. In particular, the polynomial limit of a paired
term repeats its arguments but adds only a constant to their depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open YesMetaZFC.Logic FirstOrder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_rename depth_ex)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (P E Arg shift)
open MatrixEval.Limited
open SetArithmetic (Slots)
open private LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  from Q5Bounds.Theory.Arithmetic

namespace ScreenDepth

def weight : E → Nat
  | .var _ => 0
  | .lit n => n
  | .bin _ a b => weight a + weight b + 1

def cost : MatrixEval.P → Nat
  | .eq a b | .lt a b => weight a + weight b + 1
  | .both a b | .either a b | .imp a b | .iff a b => cost a + cost b + 1
  | .all _ p | .ex _ p | .neg p => cost p + 1

open MatrixEval RejectPath

open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.matchesCode
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.anyCore
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.coreList
  from Q5Bounds.Q5.Lower.TheoryReject
open Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode (matchesCode anyCore coreList)

private theorem cBudget : depth WholenessProof.choiceFormula ≤ 210 := by decide +kernel
private theorem hBudget : depth Two.unbounded ≤ 210 := by decide +kernel
variable {B : SortContext sig} {n : Nat}

private abbrev S := ArithmeticPath.canonical
private theorem dom : depth S.domain ≤ 1000 := by decide +kernel
private theorem base : depth S.zero ≤ 1000 := by decide +kernel
private theorem step : depth S.succ ≤ 1000 := by decide +kernel
private theorem add : depth S.add ≤ 1000 := by decide +kernel
private theorem mul : depth S.mul ≤ 1000 := by decide +kernel

variable {j k : Nat} {x y z : Arg B}

inductive Small {B : SortContext sig} : Arg B → Nat → Prop where
  | var (i : Variable B N) : Small (.bvar i) 0
  | zero : Small (MatrixEval.Limited.numeral 0) 0
  | next {x : Arg B} {j : Nat} : Small x j → Small (MatrixEval.Limited.succ x) (j + 12)
  | sum {x y : Arg B} {j k : Nat} : Small x j → Small y k → Small (MatrixEval.Limited.plus x y) (max j k + 12)
  | prod {x y : Arg B} {j k : Nat} : Small x j → Small y k → Small (MatrixEval.Limited.times x y) (max j k + 12)
  | up {x : Arg B} {j k : Nat} : Small x j → j ≤ k → Small x k

theorem Small.shifted (h : Small x k) : Small (shift x) k := by
  induction h with
  | var i => exact .var (.there i)
  | zero => exact .zero
  | next _ ih => exact .next ih
  | sum _ _ a b => exact .sum a b
  | prod _ _ a b => exact .prod a b
  | up _ e ih => exact .up ih e

private theorem pairGraph {n} (p q : HF.Formula (n+2)) (u : HF.Formula 3)
    (ρ : Fin 3 → Fin (n+2)) (a : depth p ≤ 1000+j) (b : depth q ≤ 1000+k)
    (c : depth u ≤ 1000) :
    depth (ex (ex (andF p (andF q (SetArithmetic.rename ρ u))))) ≤ 1000+(max j k+12) := by
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  omega

theorem Small.graph (h : Small x k) (s : Slots B [] n) (t : Fin n) :
    depth (SetArithmetic.graph S s t x) ≤ 1000+k := by
  induction h generalizing n with
  | var i => rw [SetArithmetic.graph]; exact Nat.zero_le _
  | zero => rw [MatrixEval.Limited.numeral,SetArithmetic.graph,depth_rename]; exact base
  | next _ ih =>
    rw [MatrixEval.Limited.succ,SetArithmetic.graph]
    change depth (ex (andF _ _)) ≤ _
    rw [depth_ex,depth_and,depth_rename]
    have a := ih s.up 0
    have b := step
    omega
  | sum _ _ ih jh =>
    rw [MatrixEval.Limited.plus,SetArithmetic.graph]
    exact pairGraph _ _ _ _ (ih s.up.up 1) (jh s.up.up 0) add
  | prod _ _ ih jh =>
    rw [MatrixEval.Limited.times,SetArithmetic.graph]
    exact pairGraph _ _ _ _ (ih s.up.up 1) (jh s.up.up 0) mul
  | up _ e ih => exact (ih s t).trans (Nat.add_le_add_left e _)

private def Fits (p : MatrixEval.Limited.Form B) (k : Nat) :=
  ∀ ⦃n : Nat⦄ (s : Slots B [] n), depth (SetArithmetic.formula S s p) ≤ 1000+k

variable {p q : MatrixEval.Limited.Form B}

private theorem Fits.up (h : Fits p j) (e : j ≤ k) : Fits p k :=
  fun ⦃_n⦄ s => (h s).trans (Nat.add_le_add_left e _)

private theorem eq (l : Small x j) (r : Small y k) :
    Fits (.equal x y) (max j k+6) := by
  intro n s
  rw [SetArithmetic.formula]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and]
  have a := l.graph s.up 0
  have b := r.graph s.up 0
  omega

private theorem Fits.and (a : Fits p j) (b : Fits q k) : Fits (p.conj q) (max j k + 3) := by
  intro n s
  rw [SetArithmetic.formula]
  change depth (andF _ _) ≤ _
  rw [depth_and]
  have h := a s
  have g := b s
  omega

private theorem Fits.neg (a : Fits p j) : Fits p.neg (j+1) := by
  intro n s
  rw [SetArithmetic.formula]
  change depth (.imp _ .bot) ≤ _
  rw [depth,depth]
  have h := a s
  omega

private theorem Fits.arrow (a : Fits p j) (b : Fits q k) : Fits (p.imp q) (max j k + 1) := by
  intro n s
  rw [SetArithmetic.formula,depth]
  have h := a s
  have g := b s
  omega

private theorem Fits.or (a : Fits p j) (b : Fits q k) : Fits (p.disj q) (max j k + 2) :=
  (a.neg.arrow b).up (by omega)

private theorem Fits.both (a : Fits p j) (b : Fits q k) : Fits (p.iff q) (max j k + 4) :=
  ((a.arrow b).and (b.arrow a)).up (by omega)

private theorem Fits.exists {p : MatrixEval.Limited.Form (N::B)} (a : Fits p j) :
    Fits (.existsE N p) (j + 6) := by
  intro n s
  rw [SetArithmetic.formula]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and,depth_rename]
  have h := a s.bind
  have g := dom
  omega

private theorem Fits.all {p : MatrixEval.Limited.Form (N::B)} (a : Fits p j) :
    Fits (.forallE N p) (j + 2) := by
  intro n s
  rw [SetArithmetic.formula,depth,depth,depth_rename]
  have h := a s.bind
  have g := dom
  omega

private theorem lt (l : Small x j) (r : Small y k) :
    Fits (RawEndpoint.lt x y) (max j k + 36) :=
  (eq (l.shifted.sum (.next (.var .here))) r.shifted).exists.up (by omega)

private theorem exBound {p : MatrixEval.Limited.Form (N::B)} (a : Small x j) (h : Fits p k) :
    Fits (exLt x p) (max j k + 45) :=
  ((lt (.var .here) a.shifted).and h).exists.up (by omega)

private theorem allBound {p : MatrixEval.Limited.Form (N::B)} (a : Small x j) (h : Fits p k) :
    Fits (allLt x p) (max j k + 40) :=
  ((lt (.var .here) a.shifted).arrow h).all.up (by omega)

private theorem opDepth (op : Op) (a : Small x 0) (b : Small y 0) (c : Small z 0) :
    Fits (operation x y z op) 100 := by
  cases op
  · exact (eq (a.sum b) c).up (by decide)
  · exact (eq (a.prod b) c).up (by decide)
  · exact (((lt a b).arrow (eq ((b.prod b).sum a) c)).and
      ((lt a b).neg.arrow (eq (((a.prod a).sum a).sum b) c))).up (by decide)

private theorem literal (n : Nat) : Small (B:=B) (MatrixEval.Limited.numeral n) (12*n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [Nat.mul_succ]; exact ih.next

variable {ρ : Nat → Arg B}
private def Ready (ρ : Nat → Arg B) := ∀ i, Small (ρ i) 0

private theorem Ready.push (a : Ready ρ) : Ready (wks ρ) := fun i => (a i).shifted

private theorem Ready.assignAt (a : Ready ρ) (i : Nat) : Ready (MatrixEval.Limited.assign ρ i) := by
  intro j
  unfold MatrixEval.Limited.assign
  split
  · exact .var .here
  · exact (a j).shifted

private theorem Ready.limit (a : Ready ρ) (x : E) : Small (bound ρ x) (48*weight x+12) := by
  induction x with
  | var i => exact (a i).next
  | lit n => exact (literal n).next.up (by rw [weight]; omega)
  | bin op x y h g =>
    exact ((((h.prod h).sum (g.prod g)).sum ((h.prod g).sum (h.sum g))).next).up (by rw [weight]; omega)

private theorem Ready.term (a : Ready ρ) (c : Small z 0) (x : E) :
    Fits (MatrixEval.Limited.graph ρ z x) (200 * (weight x + 1)) := by
  induction x generalizing B with
  | var i => exact (eq (a i) c).up (by rw [weight]; decide)
  | lit n => exact (eq (literal n) c).up (by rw [weight]; omega)
  | bin op x y ih jh =>
    rw [MatrixEval.Limited.graph]
    have u := exBound (a.push.limit y) ((jh a.push.push (.var .here)).and
      (opDepth op (.var (.there .here)) (.var .here) c.shifted.shifted))
    exact (exBound (a.limit x) ((ih a.push (.var .here)).and u)).up (by rw [weight]; omega)

private theorem Ready.cmp (a : Ready ρ) (x y : E) (less : Bool) :
    Fits (MatrixEval.Limited.compareAt ρ x y less) (400 * (weight x + weight y + 1)) := by
  unfold MatrixEval.Limited.compareAt
  have endpt : Fits (B:=N::N::B)
      (if less then RawEndpoint.lt prev MatrixEval.Limited.top else .equal prev MatrixEval.Limited.top) 36 := by
    split
    · exact lt (.var (.there .here)) (.var .here)
    · exact (eq (.var (.there .here)) (.var .here)).up (by decide)
  have u := exBound (a.push.limit y) ((a.push.push.term (.var .here) y).and endpt)
  exact (exBound (a.limit x) ((a.push.term (.var .here) x).and u)).up (by omega)

private theorem Ready.form (a : Ready ρ) (c : Small z 0) (p : MatrixEval.P) :
    Fits (MatrixEval.Limited.compile z ρ p) (400 * cost p) := by
  induction p generalizing B with
  | eq x y => exact a.cmp x y false
  | lt x y => exact a.cmp x y true
  | neg p ih => exact (ih a c).neg.up (by rw [cost]; omega)
  | either p q ih jh => exact ((ih a c).or (jh a c)).up (by rw [cost]; omega)
  | both p q ih jh => exact ((ih a c).and (jh a c)).up (by rw [cost]; omega)
  | imp p q ih jh => exact ((ih a c).arrow (jh a c)).up (by rw [cost]; omega)
  | iff p q ih jh => exact ((ih a c).both (jh a c)).up (by rw [cost]; omega)
  | all i p ih => exact (allBound c (ih (a.assignAt i) c.shifted)).up (by rw [cost]; omega)
  | ex i p ih => exact (exBound c (ih (a.assignAt i) c.shifted)).up (by rw [cost]; omega)

private theorem init : Ready MatrixEval.registers := by
  intro i
  rcases i with _|(_|i)
  · exact .var (.there .here)
  · exact .var (.there (.there .here))
  · exact .zero

theorem search_depth (p : MatrixEval.P) : depth (searchF p) ≤ 1020 + 400*cost p := by
  have h := init.form (.var .here) p LaverWA0.SetArithmetic.noSlots.bind.bind.bind
  rw [searchF,depth_ex,depth_and,depth_ex,depth_and]
  have h₂ : depth (VonNeumannArithmetic.number (0 : Fin 2)) ≤ 1000 := by decide +kernel
  have h₃ : depth (VonNeumannArithmetic.number (0 : Fin 3)) ≤ 1000 := by decide +kernel
  unfold S at h
  unfold MatrixEval.Limited.top
  omega

open WholenessProof (lang)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk from Q5Bounds.Theory.WholenessProof
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixedTerm
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixedArgs from Q5Bounds.Q5.Lower.RejectRoot

private def limit (d : Nat) : Nat := 4096 * 2^d
private theorem twice (d : Nat) : limit (d+1) = limit d + limit d := by
  unfold limit; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
private theorem mono {d e : Nat} (h : d ≤ e) : limit d ≤ limit e :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
private theorem leaf (d : Nat) : 4096 ≤ limit d := mono (Nat.zero_le d)

private def trees (t : Pattern) : Nat :=
  weight (t.read (E.lit 0) (.lit 0) (.lit 0) (.lit 0))

private theorem treeLeaf (i : Nat) : trees (.lit i) = i := rfl
private theorem node (p q : Pattern) : trees (.node p q) = trees p + trees q + 1 := rfl

-- Under a binder the indices get one unit larger. The remaining depth
-- decreases, so their sum stays bounded by the depth of the sentence.
private theorem encode (p : HF.Formula n) {B : SortContext lang}
    (v : Fin n → Term lang B [] ()) (d : Nat) (safe : depth p + d ≤ 210)
    (scope : ∀ i, ∃ j : Variable B (), v i = .bvar j ∧ j.index ≤ d) :
    trees (Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (LaverWA0.WholenessProof.onTuple p v)) + 12 ≤ limit (depth p) := by
  induction p generalizing B d with
  | bot => exact (show 13 ≤ 4096 by decide)
  | eq i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple, es, et]
    change 3 + ((0 + s.index + 1) + (0 + t.index + 1) + 1) + 1 + 12 ≤ 4096
    omega
  | mem i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple, es, et]
    change 2 + ((0 + s.index + 1) + (0 + t.index + 1 + (0 : Nat) + 1) + 1) + 1 + 12 ≤ 4096
    omega
  | imp p q ih jh =>
    rw [depth] at safe
    rw [depth,twice,LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,node,node,treeLeaf]
    have l := (ih v d (by omega) scope).trans (mono (Nat.le_max_left _ (depth q)))
    have r := (jh v d (by omega) scope).trans (mono (Nat.le_max_right (depth p) _))
    omega
  | all p ih =>
    rw [depth] at safe
    rw [depth,twice,LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,node,treeLeaf]
    have h := ih (Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ v)) (d+1) (by omega) (by
      intro i
      refine Fin.cases ⟨.here,rfl,Nat.zero_le _⟩ ?_ i
      intro j
      obtain ⟨s,e,u⟩ := scope j
      rw [Fin.cases_succ,Function.comp_apply,e]
      exact ⟨.there s,rfl,Nat.succ_le_succ u⟩)
    have := leaf (depth p)
    omega

private theorem matchesCost (p : HF.Formula 0) (h : depth p ≤ 210) :
    cost (matchesCode (WholenessProof.pureSentence p)) ≤ limit 210 := by
  have ok := (encode p (B:=[]) Fin.elim0 0 h (fun i => Fin.elim0 i)).trans (mono h)
  change 0 + trees (Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (WholenessProof.pureSentence p)) + 1 ≤ limit 210
  unfold WholenessProof.pureSentence
  omega

-- The direct recursors avoid the large intermediate terms generated by
-- the equation compiler when the kernel evaluates the five fixed tests.
private def size : E → Nat :=
  E.rec (motive:=fun _ => Nat) (fun _ => 0) id (fun _ _ _ x y => x+y+1)

private def count : MatrixEval.P → Nat :=
  let compare := fun x y => size x + size y + 1
  let combine := fun _ _ x y => x + y + 1
  let quant := fun _ _ x => x + 1
  MatrixEval.P.rec (motive:=fun _ => Nat) compare compare (fun _ x => x+1)
    combine combine combine combine quant quant

private theorem weight_eq (e : E) : weight e = size e := by
  induction e <;> simp only [weight, size, id, *]

private theorem cost_eq (t : MatrixEval.P) : cost t = count t := by
  induction t <;> simp only [cost, weight_eq, count, *]

private theorem plainCost : cost MatrixEval.RejectChecks.plain ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem instCost : cost (report Inst.bad) ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem unaryCost : cost (report Unary.bad) ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem numCost : cost MatrixEval.RejectRoot.Numeric.bad ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem matchCost : cost MatrixEval.compareRoot ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem aux (as : List PureZFCore.Axiom) :
    cost (anyCore as) ≤ as.length * (limit 210 + 1) + 1 := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have h : depth (PureZFCore.sentence a) ≤ 210 := by cases a <;> decide +kernel
    rw [anyCore,cost,List.length_cons,Nat.succ_mul]
    have e := matchesCost _ h
    omega

private theorem fixedCost : cost TheoryCode.fixed ≤ 2^230 := by
  have h₁ := aux coreList
  rw [show coreList.length = 6 from rfl] at h₁
  have h₂ := matchesCost _ cBudget
  have h₃ := matchesCost _ hBudget
  have limit210 : limit 210 = 2^222 := by decide +kernel
  rw [TheoryCode.fixed,cost,cost,WholenessProof.choice,superTwoSentence]
  rw [limit210] at h₁ h₂ h₃
  omega

private theorem weight_pair (a b : E) : weight (Coding.pair a b) = weight a + weight b + 1 := rfl

private theorem missingCost : cost TheoryCode.missing ≤ 80000000 := by rw [cost_eq]; decide +kernel
private theorem childCost : cost RejectPath.child ≤ 80000000 := by rw [cost_eq]; decide +kernel
private theorem flagCost : cost (RejectPath.flag 5) ≤ 80000000 := by rw [cost_eq]; decide +kernel

private theorem reportBound (p : MatrixEval.P) : cost (report p) ≤ cost p + 400000000 := by
  have c := childCost
  have d := flagCost
  simp only [report,RejectPath.step,cost,weight_pair,weight]
  omega

private theorem wrapper (p q : MatrixEval.P) (a : cost p ≤ 2^230) (b : cost q ≤ 80000000) :
    cost (MatrixEval.P.both (.eq (.var 7) (.lit 27))
      (.either (.neg (.eq (.var 8) (.lit 0)))
        (.ex 9 (.ex 10 (.both (.eq (.var 6) (Coding.pair (E.var 9) (.var 10)))
          (.both (.neg p) q)))))) + 400000000 ≤ 2^235 := by
  simp only [cost,weight_pair,weight]
  omega

private theorem payloadCost : cost TheoryCode.bad + 400000000 ≤ 2^235 := by
  rw [TheoryCode.bad]
  exact wrapper _ _ fixedCost missingCost

private theorem coreCost : cost (report TheoryCode.bad) ≤ 2^235 :=
  (reportBound TheoryCode.bad).trans payloadCost

theorem total : cost MatrixEval.reject ≤ 2^240 := by
  rw [MatrixEval.reject, cost, RejectRoot.Numeric.combined, cost, Unary.full, cost,
    Unary.combined, cost, Inst.combined, cost]
  have a := plainCost
  have b := instCost
  have c := unaryCost
  have d := numCost
  have e := coreCost
  have f := matchCost
  omega

end ScreenDepth

private theorem acceptableDepthCore (p : MatrixEval.P)
    (a : depth (searchF p) ≤ 1020 + 400 * 2^240) :
    depth (andF (VonNeumannArithmetic.number 0) (.imp (searchF p) .bot)) ≤ 2^250 := by
  have b : depth (VonNeumannArithmetic.number (0 : Fin 1)) ≤ 1000 := by decide +kernel
  rw [depth_and, depth, depth]
  omega

theorem acceptable_depth : depth acceptable ≤ 2^250 :=
  acceptableDepthCore _ ((ScreenDepth.search_depth _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 400 ScreenDepth.total) 1020))

end Q5Bounds.Frontend.CodeInduction.Line
end
