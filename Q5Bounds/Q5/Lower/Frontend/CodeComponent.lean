import Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodeAll

/-! # The second component of a paired request

The root may equal its request. The predecessor axiom separates a zero
difference from a positive difference, so equality can be passed straight
to the inclusive readout rule.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Numeric (upTo)
open private Eqn sym trans liftLeft liftRight addZero comm assoc mulRight mulZero mulSucc
  inst seq3 S Z U V from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

private def hasPred (i : Variable F Kind.num) : Form F :=
  (.equal (number (.there i)) (succ (number .here)) : Form (.num :: F)).existsFreeTop Kind.num

private theorem predecessor (i : Variable F Kind.num) :
    Deduction Γ ((Formula.equal (number i) zero).disj (hasPred i)) 16 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .predecessor)
  have a : Deduction Γ (.forallE .num ((Formula.equal U Z).disj (.existsE .num (.equal V (S U))))) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound (number i)).enlarge (by change 3 ≤ 16; decide) le_rfl

private abbrev positive (i : Variable F Kind.num) (Γ : Assumptions F) :=
  Formula.equal (number (.there i)) (succ (number (F := .num :: F) .here)) ::
    liftHyps .num (hasPred i :: Γ)

private theorem splitPred (i j k : Variable F Kind.num)
    (l : Deduction (.equal (number i) zero :: Γ) (upTo j k) 16 d)
    (r : Deduction (positive i Γ) (upTo (.there j) (.there k)) 16 d) :
    Deduction Γ (upTo j k) 16 (d+10) := by
  let c := Formula.equal (number (.there i)) (succ (number (F := .num :: F) .here))
  have u : Deduction (hasPred i :: Γ) (upTo j k) 16 (d+4) := by
    apply (Deduction.exE (b := c) (q := upTo j k) (.hyp .here) r).enlarge
    · change 16 ≤ 16; decide
    · omega
  obtain ⟨p,pr,ph⟩ := predecessor (Γ := Γ) i
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨p.orE a b,?_,?_⟩
  · simp only [orE,Proof.rank]
    change max p.rank (max (max b.rank 2) (max (max a.rank 2) 6)) ≤ 16
    omega
  · simp only [orE,height]; omega

private theorem zeroDiff (i j t : Variable F Kind.num)
    (e : Ref Γ (.equal (number t) zero))
    (h : Ref Γ (.equal (plus (number i) (number t)) (number j))) :
    Deduction Γ (upTo i j) 16 20 := by
  have eq : Eqn Γ (number t) zero 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (number i) (number t)) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  obtain ⟨u,ur,uh⟩ := trans (sym a) (trans (liftRight (number i) eq) (addZero (number i)))
  refine ⟨u.orR, ?_, ?_⟩
  · simp only [orR,rank]; change max u.rank 2 ≤ 16; omega
  · simp only [orR,height]; omega

private theorem positiveDiff (i j t n : Variable F Kind.num)
    (e : Ref Γ (.equal (number t) (succ (number n))))
    (h : Ref Γ (.equal (plus (number i) (number t)) (number j))) :
    Deduction Γ (upTo i j) 16 20 := by
  have eq : Eqn Γ (number t) (succ (number n)) 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (number i) (number t)) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  have u := trans (liftRight (number i) (sym eq)) a
  have v : Deduction Γ (lt (number i) (number j)) 16 10 := by
    refine Deduction.exIBound (k := 16) _ (number n) ?_
    exact u.enlarge le_rfl (by decide)
  obtain ⟨v,vr,vh⟩ := v
  refine ⟨v.orL, ?_, ?_⟩
  · simp only [orL,rank]; change max v.rank 2 ≤ 16; omega
  · simp only [orL,height]; omega

private abbrev three : Ctx := [.num,.num,.num]

private theorem leOfAdd (i j : Variable F Kind.num) (t : Num F)
    (h : Eqn Γ (plus (number i) t) (number j) d) :
    Deduction Γ (upTo i j) 16 (max d (Γ.length + 32) + 1) := by
  let a : Variable three Kind.num := .here
  let b : Variable three Kind.num := .there .here
  let c : Variable three Kind.num := .there (.there .here)
  let q := Formula.equal (plus (number a) (number c)) (number b)
  have e : Deduction [q] (upTo a b) 16 (20+10) := by
    apply splitPred c
    · exact zeroDiff a b c .here (.there .here)
    · exact positiveDiff (.there a) (.there b) (.there c) .here .here (.there (.there .here))
  have u : Deduction Γ ((Formula.equal (plus (number i) t) (number j)).imp (upTo i j))
      16 (32+Γ.length) := inst (seq3 (number i) (number j) t) (p := q.imp (upTo a b)) e.intro
  exact (u.mp h).enlarge le_rfl (by omega)

private theorem squareZero (i j : Variable F Kind.num) (x : Num F)
    (e : Ref Γ (.equal (number i) zero))
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 80) := by
  have eq : Eqn Γ (number i) zero 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (times (number i) (number i)) x) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  have square := trans (mulRight (number i) eq) (mulZero (number i))
  have b := trans (liftLeft x (trans eq (sym square))) a
  exact (leOfAdd i j x b).enlarge le_rfl (by omega)

private theorem squareSucc (i j n : Variable F Kind.num) (x : Num F)
    (e : Ref Γ (.equal (number i) (succ (number n))))
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 80) := by
  have eq : Eqn Γ (number i) (succ (number n)) 0 := (Deduction.hyp e).enlarge (by decide) le_rfl
  have a : Eqn Γ (plus (times (number i) (number i)) x) (number j) 0 :=
    (Deduction.hyp h).enlarge (by decide) le_rfl
  let t := times (number i) (number n)
  have square := trans (mulRight (number i) eq) (mulSucc (number i) (number n))
  have b := trans (liftLeft x (trans (comm (number i) t) (sym square))) a
  have c := trans (sym (assoc (number i) t x)) b
  exact (leOfAdd i j (plus t x) c).enlarge le_rfl (by omega)

private theorem squareSum (i j : Variable F Kind.num) (x : Num F)
    (h : Ref Γ (.equal (plus (times (number i) (number i)) x) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 94) := by
  apply (splitPred (Γ := Γ) (d := Γ.length + 84) i i j _ _).enlarge le_rfl le_rfl
  · exact (squareZero i j x .here (.there h)).enlarge le_rfl (by rw [List.length_cons]; omega)
  · let z : Num (.num :: F) := x.weakenFree Kind.num
    have u : Ref (positive i Γ)
        (.equal (plus (times (number (.there i)) (number (.there i))) z) (number (.there j))) :=
      .there (.there (Numeric.shift .num h))
    apply (squareSucc (Γ := positive i Γ) (.there i) (.there j) .here z .here u).enlarge le_rfl
    simp only [positive,liftHyps,List.length_cons,List.length_map]; omega

private theorem component (i j : Variable F Kind.num) (x : Num F)
    (p : Ref Γ (pair x (number i) (number j))) :
    Deduction Γ (upTo i j) 16 (Γ.length + 112) := by
  let u := lt x (number i)
  have l : Deduction (u :: Γ) (upTo i j) 16 (Γ.length + 104) := by
    have f : Deduction (u :: Γ) (pair x (number i) (number j)) 0 0 := .hyp (.there p)
    have a := f.left.mp (.hyp .here)
    apply (a.cut (squareSum i j x .here)).enlarge
    · change 16 ≤ 16; decide
    · rw [List.length_cons,List.length_cons]; omega
  have r : Deduction (u.neg :: Γ) (upTo i j) 16 (Γ.length + 104) := by
    have f : Deduction (u.neg :: Γ) (pair x (number i) (number j)) 0 0 := .hyp (.there p)
    let t := plus (times x x) x
    have a : Eqn (u.neg :: Γ) (plus t (number i)) (number j) 2 :=
      (f.right.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) le_rfl
    apply (leOfAdd i j t (trans (comm (number i) t) a)).enlarge le_rfl
    rw [List.length_cons]; omega
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := r
  refine ⟨Proof.byCases u a b,?_,?_⟩
  · simp only [Proof.byCases,rank]
    change max (max b.rank 2) (max (max a.rank 2) 5) ≤ 16
    omega
  · simp only [Proof.byCases,height]; omega

/-- For a decoded pair the second component is at most the input.
The comparison has exactly the orientation needed by `Numeric.guardedRoot`. -/
theorem pairUpTo (i j : Variable F Kind.num) {x : Num F} {r : Nat}
    (p : Deduction Γ (pair x (number i) (number j)) r d) :
    Deduction Γ (upTo i j) (max r 32) (max d Γ.length + 256) := by
  apply (p.cut (component i j x .here)).enlarge
  · change max r (max 16 3) ≤ _
    omega
  · rw [List.length_cons]; omega

end Q5Bounds.Frontend.CodeInduction.Root
