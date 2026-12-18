import Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder

/-! # Every numerical code splits into two fields

The square-shell proof supplies a side, an offset and a remainder.
In the first half we put the offset first. In the second half we
put the side first. This yields a proof for the verifier's actual
two-implication pairing relation.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open private Eqn seq1 inst N U V S A M from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open Shell (lower upper slot covers)

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

/-- Both variables are ordinary numerical binders. The outer one is
the first component of the ordered pair. -/
def decomposition (z : Num F) : Form F :=
  ((pair (.fvar (.there .here)) (.fvar .here)
    ((z.weakenFree Kind.num).weakenFree Kind.num)).existsFreeTop Kind.num).existsFreeTop Kind.num

private abbrev v (i : Variable F Kind.num) : Num F := .fvar i

private theorem introduce (i j n : Variable F Kind.num)
    (hit : Deduction Γ (pair (v i) (v j) (v n)) 16 d) :
    Deduction Γ (decomposition (v n)) 16 (d+2) := by
  let p := pair (.fvar (.there .here)) (.fvar .here)
    (v (F := .num :: .num :: F) (.there (.there n)))
  let q := pair (v (.there i)) (.fvar .here) (v (F := .num :: F) (.there n))
  obtain ⟨a,ar,ah⟩ := hit
  let u : Proof Γ (q.existsFreeTop Kind.num) := .exI q (v j) a
  refine ⟨.exI (p.existsFreeTop Kind.num) (v i) u,?_,?_⟩
  · erw [rank_exI]
    unfold u
    erw [rank_exI]
    change max (max a.rank 4) 4 ≤ 16
    omega
  · erw [height_exI]
    unfold u
    erw [height_exI]
    exact Nat.add_le_add_right ah 2

private theorem firstArm (f : Eqn Γ (plus (times y y) x) z d)
    (less : Deduction Γ (lt x y) 16 e) :
    Deduction Γ (pair x y z) 16 (max d e + 10) := by
  obtain ⟨p,pr,ph⟩ := f
  obtain ⟨u,ur,uh⟩ := less
  let a : Proof Γ ((lt x y).imp (.equal (plus (times y y) x) z)) := .intro (p.weaken _)
  let b : Proof Γ ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z)) :=
    .intro (.falseE (.contradiction (u.weaken _) (.hyp .here)))
  refine ⟨a.andI b,?_,?_⟩
  · simp only [rank_andI,a,b,falseE,rank_contradiction,rank,formulaRank,pair,lt]
    change max (max (max (max 0 (max u.rank 4)) 2) 2) (max (max p.rank 2) 6) ≤ 16
    omega
  · erw [height_andI]
    simp only [a,b,falseE,height_contradiction,height]
    omega

private theorem secondArm (f : Eqn Γ (plus (plus (times x x) x) y) z d)
    (less : Deduction Γ (lt x y).neg 16 e) :
    Deduction Γ (pair x y z) 16 (max d e + 10) := by
  obtain ⟨p,pr,ph⟩ := f
  obtain ⟨u,ur,uh⟩ := less
  let a : Proof Γ ((lt x y).imp (.equal (plus (times y y) x) z)) :=
    .intro (.falseE (.contradiction (.hyp .here) (u.weaken _)))
  let b : Proof Γ ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z)) :=
    .intro (p.weaken _)
  refine ⟨a.andI b,?_,?_⟩
  · simp only [rank_andI,a,b,falseE,rank_contradiction,rank,formulaRank,pair,lt]
    change max (max p.rank 2) (max (max (max (max u.rank (max 0 4)) 2) 2) 6) ≤ 16
    omega
  · erw [height_andI]
    simp only [a,b,falseE,height_contradiction,height]
    omega

private theorem leftField (n k i j : Variable F Kind.num)
    (s : Ref Γ (lower (v n) (v k) (v i) (v j))) :
    Deduction Γ (decomposition (v n)) 16 (Γ.length + 110) := by
  have a := Deduction.hyp s
  have b : Eqn Γ (plus (times (v k) (v k)) (v i)) (v n) 1 :=
    a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
  have c : Eqn Γ (plus (v i) (succ (v j))) (v k) 1 :=
    a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
  have l : Deduction Γ (lt (v i) (v k)) 16 2 := by
    unfold lt
    apply Deduction.exIBound (k := 16) _ (v j)
    exact c
  exact (introduce i k n (firstArm b l)).enlarge le_rfl (by omega)

private theorem rightField (n k i j : Variable F Kind.num)
    (s : Ref Γ (upper (v n) (v k) (v i) (v j))) :
    Deduction Γ (decomposition (v n)) 16 (Γ.length + 110) := by
  have a := Deduction.hyp s
  have b : Eqn Γ (plus (plus (times (v k) (v k)) (v k)) (v i)) (v n) 1 :=
    a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
  have c : Eqn Γ (plus (v i) (v j)) (v k) 1 :=
    a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
  exact (introduce k i n (secondArm b (noReverse c))).enlarge le_rfl (by omega)

private theorem releaseFields (n k i j : Variable F Kind.num)
    (s : Ref Γ (slot (v n) (v k) (v i) (v j))) (heightBound : Γ.length + 120 ≤ d) :
    Deduction Γ (decomposition (v n)) 16 d := by
  have l := leftField (Γ := lower (v n) (v k) (v i) (v j) :: Γ) n k i j .here
  have u := rightField (Γ := upper (v n) (v k) (v i) (v j) :: Γ) n k i j .here
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨(Proof.hyp s).orE a b,?_,?_⟩
  · simp only [orE,rank]
    change max 0 (max (max b.rank 4) (max (max a.rank 4) 8)) ≤ 16
    omega
  · rw [List.length_cons] at ah bh
    simp only [orE,height]
    omega

private theorem openField {b : Formula language [.num] F} {q : Form F}
    (small : formulaRank b = 0) (out : formulaRank q = 2)
    (body : Deduction (b.openBoundTop Kind.num :: liftHyps .num (.existsE .num b :: Γ))
      (q.weakenFree Kind.num) 16 d) :
    Deduction (.existsE .num b :: Γ) q 16 (d + 4) := by
  obtain ⟨p,r,h⟩ := body
  let t : Proof (.existsE .num b :: Γ) (.existsE .num b) := .hyp .here
  refine ⟨t.exEBound p,?_,?_⟩
  · rw [rank_exEBound,small,out]; change max 0 (max p.rank 7) ≤ 16; omega
  · rw [height_exEBound]; change max 0 (p.height+3) + 1 ≤ _; omega

private theorem readShell (n : Variable F Kind.num) :
    Deduction (covers (v n) :: Γ) (decomposition (v n)) 16 (Γ.length + 140) := by
  refine openField (d := Γ.length+136) ?_ ?_ ?_
  · rfl
  · rfl
  refine openField (d := Γ.length+132) ?_ ?_ ?_
  · rfl
  · rfl
  refine openField (d := Γ.length+128) ?_ ?_ ?_
  · rfl
  · rfl
  refine releaseFields (.there (.there (.there n))) (.there (.there .here))
    (.there .here) .here .here ?_
  simp only [List.length_cons,liftHyps,List.length_map]
  omega

private def inserted {s : Kind} (n : FirstOrder.Term language [] F s) :
    FirstOrder.Term language [.num,.num] F s :=
  let t : FirstOrder.Term language [.num] (.num :: F) s :=
    ((n.weakenFree Kind.num).weakenFree Kind.num).substituteMapped
      (VariableSubstitution.abstractBound (σ := language) Kind.num) (VariableSubstitution.abstractFreeTop (σ := language))
  t.substituteMapped (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.abstractBound (σ := language) Kind.num))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.abstractFreeTop (σ := language)))

private theorem insertedEq {s : Kind} (n : FirstOrder.Term language [] F s) :
    inserted n = (n.weakenBound Kind.num).weakenBound Kind.num := by
  match n with
  | .fvar _ => rfl
  | .bvar j => nomatch j
  | .app CutoffCompactness.Func.zero .nil | .app CutoffCompactness.Func.graph .nil |
    .app (CutoffCompactness.Func.cutoff _) .nil => rfl
  | .app CutoffCompactness.Func.numeralName (.cons a .nil) =>
    exact congrArg (fun x : N [.num,.num] F => nu x) (insertedEq a)
  | .app CutoffCompactness.Func.succ (.cons a .nil) =>
    exact congrArg (fun x : N [.num,.num] F => S x) (insertedEq a)
  | .app CutoffCompactness.Func.add (.cons a (.cons b .nil)) =>
    exact congrArg₂ (fun x y : N [.num,.num] F => A x y) (insertedEq a) (insertedEq b)
  | .app CutoffCompactness.Func.mul (.cons a (.cons b .nil)) =>
    exact congrArg₂ (fun x y : N [.num,.num] F => M x y) (insertedEq a) (insertedEq b)
termination_by n.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private def body (n : N [.num,.num] F) : Form F :=
  let l : Formula language [.num,.num] F :=
    .existsE .num (.equal (A (.bvar (.there (.there .here))) (S U)) V)
  .existsE .num (.existsE .num
    ((l.imp (.equal (A (M U U) V) n)).conj (l.neg.imp (.equal (A (A (M V V) V) U) n))))

private theorem bodyEq (n : Num F) :
    decomposition n = body ((n.weakenBound Kind.num).weakenBound Kind.num) := by
  rw [← insertedEq]
  rfl

/-- A numerical proof, so the assignment of the free parameters is
unrestricted. No heredity hypotheses enter the argument. -/
theorem pairExists (n : Num F) : Deduction Γ (decomposition n) 16 (Γ.length + 302) := by
  let i : Variable [.num] Kind.num := .here
  have c : Deduction [] (decomposition (v i)) 16 301 := by
    exact (Shell.all (v i)).cut (readShell i)
  have r := inst (Γ := Γ) (seq1 n) c
  rw [bodyEq]
  exact r.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
