import Q5Bounds.Q5.Lower.Frontend.CodeRootTerms
import Q5Bounds.Q5.Lower.Frontend.ClassCost

/-! # Costed arithmetic in the verifier's numerical sort

All arithmetic here is derived from the frontend PA leaves. Induction
is performed with numerical parameters alone. Substitution then permits
arbitrary terms and additional assumptions in the caller's scope.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

private abbrev Eqn (Γ : Assumptions F) (x y : Num F) (d : Nat) :=
  Deduction Γ (.equal x y) 16 d

private theorem refl (x : Num F) : Eqn Γ x x 0 :=
  ⟨.eqRefl x, by change 0 ≤ 16; decide, le_rfl⟩

private theorem sym (h : Eqn Γ x y d) : Eqn Γ y x (d+2) := by
  let p : Formula language [.num] F := .equal (.bvar .here) (x.weakenBound Kind.num)
  have a : Eqn Γ x x 0 := refl x
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! a
  simpa [p] using! h.eqSubstBound p b

private theorem trans (h : Eqn Γ x y d) (g : Eqn Γ y z e) :
    Eqn Γ x z (max d (e+1) + 1) := by
  let p : Formula language [.num] F := .equal (x.weakenBound Kind.num) (.bvar .here)
  have b : Deduction Γ (p.instantiateTop y) 16 d := by simpa [p] using! h
  simpa [p] using! g.eqSubstBound p b

private theorem liftSucc (h : Eqn Γ x y d) : Eqn Γ (succ x) (succ y) (d+2) := by
  let p : Formula language [.num] F := .equal ((succ x).weakenBound Kind.num)
    (.app (σ := language) .succ (.cons (.bvar .here) .nil))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (succ x)
  simpa [p] using! h.eqSubstBound p b

private theorem liftLeft (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (plus x z) (plus y z) (d+2) := by
  let p : Formula language [.num] F := .equal ((plus x z).weakenBound Kind.num)
    (.app (σ := language) .add (.cons (.bvar .here) (.cons (z.weakenBound Kind.num) .nil)))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (plus x z)
  simpa [p] using! h.eqSubstBound p b

private theorem liftRight (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (plus z x) (plus z y) (d+2) := by
  let p : Formula language [.num] F := .equal ((plus z x).weakenBound Kind.num)
    (.app (σ := language) .add (.cons (z.weakenBound Kind.num) (.cons (.bvar .here) .nil)))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (plus z x)
  simpa [p] using! h.eqSubstBound p b

private abbrev N (B F : Ctx) := FirstOrder.Term language B F .num
private abbrev Z {B F} : N B F := .app (σ := language) .zero .nil
private abbrev S {B F} (x : N B F) : N B F := .app (σ := language) .succ (.cons x .nil)
private abbrev A {B F} (x y : N B F) : N B F := .app (σ := language) .add (.cons x (.cons y .nil))
private abbrev M {B F} (x y : N B F) : N B F := .app (σ := language) .mul (.cons x (.cons y .nil))
private abbrev U {B F} : N (.num::B) F := .bvar .here
private abbrev V {B F} : N (.num::.num::B) F := .bvar (.there .here)

private theorem az (x : Num F) : Deduction Γ (.equal (plus x zero) x) 8 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .addZero)
  have a : Deduction Γ (.forallE .num (.equal (A U Z) U)) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound x).enlarge (by change 3 ≤ 8; decide) le_rfl

private theorem asucc (x y : Num F) : Deduction Γ (.equal (plus x (succ y)) (succ (plus x y))) 8 2 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .addSucc)
  have a : Deduction Γ (.forallE .num (.forallE .num (.equal (A V (S U)) (S (A V U))))) 4 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  have b : Deduction Γ (.forallE .num (.equal (A (x.weakenBound Kind.num) (S U)) (S (A (x.weakenBound Kind.num) U)))) 5 1 := a.allEBound x
  have h := (b.allEBound y).enlarge (show 5 ≤ 8 by decide) le_rfl
  simpa [plus,succ] using! h

private theorem addZero (x : Num F) : Eqn Γ (plus x zero) x 1 :=
  (az x).enlarge (by decide) le_rfl

private theorem addSucc (x y : Num F) : Eqn Γ (plus x (succ y)) (succ (plus x y)) 2 :=
  (asucc x y).enlarge (by decide) le_rfl

theorem ltSucc (x : Num F) : Deduction Γ (lt x (succ x)) 8 8 := by
  let p : Formula language [.num] F := .equal ((plus x (succ zero)).weakenBound Kind.num) (S U)
  have a : Deduction Γ (p.instantiateTop (plus x zero)) 8 2 := by
    simpa [p] using! asucc (Γ := Γ) x zero
  have b := (az x).eqSubstBound p a
  unfold lt
  refine Deduction.exIBound (k := 8) _ zero ?_
  simpa [p] using! b.enlarge (show _ ≤ 8 from le_rfl) (show 3 ≤ 7 by decide)

private theorem lessOfAdd (z : Num F) (h : Eqn Γ (plus x z) y d) :
    Deduction Γ (lt x (succ y)) 16 (d+6) := by
  have a := trans (addSucc x z) (liftSucc h)
  unfold lt
  refine Deduction.exIBound (k := 16) _ z ?_
  have h : Eqn Γ (plus x (succ z)) (succ y) (d+5) := a.enlarge le_rfl (by omega)
  simpa using! h

private theorem inst {G : Ctx} (σ : Actual G F) {p : Form G}
    (a : Deduction [] p 16 d) :
    Deduction Γ (p.substituteFree σ) 16 (d+1+Γ.length) := by
  obtain ⟨q,r,h⟩ := a
  refine ⟨(Proof.subst σ q).useLemma, ?_, ?_⟩
  · rw [rank_useLemma,rank]; exact r
  · rw [height_useLemma,height]; omega

private theorem inductionAt {G : Ctx} (params : ∀ i ∈ G, i = Kind.num)
    (small : G.length ≤ 2) (a b : Num (.num :: G))
    (base : Deduction [] ((Formula.equal a b).instantiateFreeTop zero) 16 d)
    (step : Deduction [.equal a b] (atSuccessor (.equal a b)) 16 d) :
    Deduction [] (.equal a b) 16 (d+9) := by
  obtain ⟨u,ur,uh⟩ := base
  obtain ⟨v,vr,vh⟩ := step
  let p := Formula.equal a b
  have ar : Arithmetic p := rfl
  let h := Proof.paInduction (Γ := []) p params ar u v
  refine ⟨Proof.allEHere (p := p) (h.lift .num), ?_, ?_⟩
  · erw [rank_allEHere,rank_lift]
    apply max_le
    · apply (rank_paInduction _ _ _ _ _).trans
      exact max_le (max_le ur vr) (by change 0 + max 8 (2*G.length + 6) ≤ 16; omega)
    · change 3 ≤ 16; decide
  · erw [height_allEHere,height_lift,height_paInduction,List.length_nil]
    apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
    · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right vh 2) (Nat.add_le_add_right uh 1)).trans (by omega))
    · omega

private abbrev seq1 (x : Num F) : Actual [.num] F :=
  VariableSubstitution.cons x VariableSubstitution.empty
private abbrev seq2 (x y : Num F) : Actual [.num,.num] F :=
  VariableSubstitution.cons x (seq1 y)
private abbrev seq3 (x y z : Num F) : Actual [.num,.num,.num] F :=
  VariableSubstitution.cons x (seq2 y z)

private theorem zeroAdd (x : Num F) : Eqn Γ (plus zero x) x (Γ.length + 20) := by
  let n : Num [.num] := .fvar .here
  have h : Eqn [] (plus zero n) n (10+9) := by
    apply inductionAt (G := []) (by simp) (by decide)
    · exact (addZero _).enlarge le_rfl (by decide)
    · have ih : Eqn [.equal (plus zero n) n] (plus zero n) n 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (addSucc zero n) (liftSucc ih)).enlarge le_rfl (by decide)
  exact (inst (seq1 x) h).enlarge le_rfl (by omega)

private theorem succAdd (x y : Num F) :
    Eqn Γ (plus (succ x) y) (succ (plus x y)) (Γ.length + 24) := by
  let a : Num [.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num] := .fvar .here
  let p := Formula.equal (plus (succ a) n) (succ (plus a n))
  have h : Deduction [] p 16 (14+9) := by
    apply inductionAt (G := [.num]) (by simp) (by decide)
    · let t : Num [.num] := .fvar .here
      exact (trans (addZero (succ t)) (sym (liftSucc (addZero t)))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus (succ a) n) (succ (plus a n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (addSucc (succ a) n) (liftSucc (trans ih (sym (addSucc a n))))).enlarge
        le_rfl (by decide)
  exact (inst (seq2 y x) h).enlarge le_rfl (by omega)

private theorem comm (x y : Num F) :
    Eqn Γ (plus x y) (plus y x) (Γ.length + 48) := by
  let a : Num [.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num] := .fvar .here
  let p := Formula.equal (plus a n) (plus n a)
  have h : Deduction [] p 16 (38+9) := by
    apply inductionAt (G := [.num]) (by simp) (by decide)
    · let t : Num [.num] := .fvar .here
      exact (trans (addZero t) (sym (zeroAdd t))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus a n) (plus n a) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (trans (addSucc a n) (liftSucc ih)) (sym (succAdd n a))).enlarge
        le_rfl (by decide)
  exact (inst (seq2 y x) h).enlarge le_rfl (by omega)

private theorem assoc (x y z : Num F) :
    Eqn Γ (plus (plus x y) z) (plus x (plus y z)) (Γ.length + 28) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (plus (plus a b) n) (plus a (plus b n))
  have h : Deduction [] p 16 (18+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      exact (trans (addZero (plus s t)) (sym (liftRight s (addZero t)))).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (plus (plus a b) n) (plus a (plus b n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      exact (trans (trans (addSucc (plus a b) n) (liftSucc ih))
        (sym (trans (liftRight a (addSucc b n)) (addSucc a (plus b n))))).enlarge le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private def Part (Γ : Assumptions F) (x y : Num F) (d : Nat) : Prop :=
  ∃ t, Eqn Γ (plus x t) y d

private theorem self (x : Num F) : Part Γ x x 1 := ⟨zero, addZero x⟩

private theorem more (z : Num F) (a : Part Γ x y d) :
    Part Γ x (plus y z) (max d Γ.length + 34) := by
  obtain ⟨t,h⟩ := a
  exact ⟨plus t z, (trans (sym (assoc x t z)) (liftLeft z h)).enlarge le_rfl (by omega)⟩

private theorem before (z : Num F) (a : Part Γ x y d) :
    Part Γ x (plus z y) (max d Γ.length + 54) := by
  obtain ⟨t,h⟩ := more z a
  exact ⟨t, (trans h (comm y z)).enlarge le_rfl (by omega)⟩

private theorem strict (a : Part Γ x y d) :
    Deduction Γ (lt x (succ y)) 16 (d+6) := by
  obtain ⟨t,h⟩ := a
  exact lessOfAdd t h

/-- The five registers of a single search all fit the common limit. -/
theorem room (a b c d e : Num F) :
    Deduction Γ (lt a (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt b (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt c (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt d (limit a b c d e)) 32 (Γ.length + 256) ∧
    Deduction Γ (lt e (limit a b c d e)) 32 (Γ.length + 256) := by
  let l := plus a b
  let r := plus c (plus d e)
  exact ⟨(strict (more r (more b (self a)))).enlarge (by decide) (by omega),
    (strict (more r (before a (self b)))).enlarge (by decide) (by omega),
    (strict (before l (more (plus d e) (self c)))).enlarge (by decide) (by omega),
    (strict (before l (before c (more e (self d))))).enlarge (by decide) (by omega),
    (strict (before l (before c (before d (self e))))).enlarge (by decide) (by omega)⟩

private theorem mulZero (x : Num F) : Eqn Γ (times x zero) zero 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .mulZero)
  have a : Deduction Γ (.forallE .num (.equal (M U Z) Z)) 2 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  exact (a.allEBound x).enlarge (by change 3 ≤ 16; decide) le_rfl

private theorem mulSucc (x y : Num F) :
    Eqn Γ (times x (succ y)) (plus (times x y) x) 2 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .mulSucc)
  have a : Deduction Γ (.forallE .num (.forallE .num (.equal (M V (S U)) (A (M V U) V)))) 4 0 := by
    cases F <;> exact ⟨p, le_rfl, le_rfl⟩
  let v := x.weakenBound Kind.num
  have b : Deduction Γ (.forallE .num (.equal (M v (S U)) (A (M v U) v))) 5 1 := a.allEBound x
  have h := (b.allEBound y).enlarge (show 5 ≤ 16 by decide) le_rfl
  simpa [v,times,plus,succ] using! h

private theorem mulLeft (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (times x z) (times y z) (d+2) := by
  let p : Formula language [.num] F := .equal ((times x z).weakenBound Kind.num)
    (M U (z.weakenBound Kind.num))
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (times x z)
  simpa [p] using! h.eqSubstBound p b

private theorem mulRight (z : Num F) (h : Eqn Γ x y d) :
    Eqn Γ (times z x) (times z y) (d+2) := by
  let p : Formula language [.num] F := .equal ((times z x).weakenBound Kind.num)
    (M (z.weakenBound Kind.num) U)
  have b : Deduction Γ (p.instantiateTop x) 16 0 := by simpa [p] using! refl (Γ := Γ) (times z x)
  simpa [p] using! h.eqSubstBound p b

private theorem exchange (a b c f : Num F) :
    Eqn Γ (plus (plus a b) (plus c f)) (plus (plus a c) (plus b f)) (Γ.length+64) := by
  have h := trans (Γ := Γ) (sym (assoc b c f))
    (trans (liftLeft f (comm b c)) (assoc c b f))
  apply (trans (trans (assoc a b (plus c f)) (liftRight a h)) (sym (assoc a c (plus b f)))).enlarge
  · exact le_rfl
  · omega

private theorem addMul (x y z : Num F) :
    Eqn Γ (times (plus x y) z) (plus (times x z) (times y z)) (Γ.length + 88) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (times (plus a b) n) (plus (times a n) (times b n))
  have h : Deduction [] p 16 (78+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      have rhs := trans (Γ := []) (liftRight (times s zero) (mulZero t))
        (trans (addZero (times s zero)) (mulZero s))
      exact (trans (mulZero (plus s t)) (sym rhs)).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (times (plus a b) n) (plus (times a n) (times b n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      have rhs := trans (Γ := [p]) (liftLeft (times b (succ n)) (mulSucc a n))
        (liftRight (plus (times a n) a) (mulSucc b n))
      have lhs := trans (mulSucc (plus a b) n) (liftLeft (plus a b) ih)
      exact (trans (trans lhs (exchange (times a n) (times b n) a b)) (sym rhs)).enlarge
        le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private theorem mulAdd (x y z : Num F) :
    Eqn Γ (times x (plus y z)) (plus (times x y) (times x z)) (Γ.length + 60) := by
  let a : Num [.num,.num,.num] := .fvar (.there (.there .here))
  let b : Num [.num,.num,.num] := .fvar (.there .here)
  let n : Num [.num,.num,.num] := .fvar .here
  let p := Formula.equal (times a (plus b n)) (plus (times a b) (times a n))
  have h : Deduction [] p 16 (50+9) := by
    apply inductionAt (G := [.num,.num]) (by simp) (by decide)
    · let s : Num [.num,.num] := .fvar (.there .here)
      let t : Num [.num,.num] := .fvar .here
      have rhs := trans (Γ := []) (liftRight (times s t) (mulZero s)) (addZero (times s t))
      exact (trans (mulRight s (addZero t)) (sym rhs)).enlarge le_rfl (by decide)
    · have ih : Eqn [p] (times a (plus b n)) (plus (times a b) (times a n)) 0 :=
        (Deduction.hyp .here).enlarge (by decide) le_rfl
      have rhs := trans (Γ := [p]) (liftRight (times a b) (mulSucc a n))
        (sym (assoc (times a b) (times a n) a))
      have lhs := trans (Γ := [p]) (mulRight a (addSucc b n)) (mulSucc a (plus b n))
      exact (trans (trans lhs (liftLeft a ih)) (sym rhs)).enlarge le_rfl (by decide)
  exact (inst (seq3 z y x) h).enlarge le_rfl (by omega)

private theorem addParts {u v : Num F} (a : Part Γ x y d) (b : Part Γ u v e) :
    Part Γ (plus x u) (plus y v) (max (max d e) (Γ.length + 64) + 8) := by
  obtain ⟨s,h⟩ := a
  obtain ⟨t,g⟩ := b
  have both := trans (liftLeft (plus u t) h) (liftRight y g)
  exact ⟨plus s t, (trans (exchange x u s t) both).enlarge le_rfl (by omega)⟩

private theorem square {s : Num F} (h : Eqn Γ (plus x s) y 0) :
    Part Γ (times x x) (times y y) (Γ.length+104) := by
  have l := trans (Γ := Γ) (liftLeft (times s (plus x s)) (sym (mulAdd x x s)))
    (sym (addMul x s (plus x s)))
  have r := trans (mulLeft (plus x s) h) (mulRight y h)
  exact ⟨plus (times x s) (times s (plus x s)),
    (trans (sym (assoc _ _ _)) (trans l r)).enlarge le_rfl (by omega)⟩

private theorem strictEq (a : Part Γ x y d) (h : Eqn Γ x z e) :
    Deduction Γ (lt z (succ y)) 16 (max d e + 12) := by
  obtain ⟨t,g⟩ := a
  have b := trans (liftLeft t (sym h)) g
  exact (lessOfAdd t b).enlarge le_rfl (by omega)

private theorem boundLeft {X Y s t : Num F}
    (a : Eqn Γ (plus x s) X 0) (b : Eqn Γ (plus y t) Y 0)
    (h : Eqn Γ (plus (times y y) x) z 4) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+200) := by
  have l := before (times X X) (square b)
  have r := before (times X Y) (more Y (show Part Γ x X 0 from ⟨s,a⟩))
  exact (strictEq (addParts l r) h).enlarge le_rfl (by omega)

private theorem boundRight {X Y s t : Num F}
    (a : Eqn Γ (plus x s) X 0) (b : Eqn Γ (plus y t) Y 0)
    (h : Eqn Γ (plus (plus (times x x) x) y) z 4) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+200) := by
  have l := more (times Y Y) (square a)
  have r := before (times X Y)
    (addParts (show Part Γ x X 0 from ⟨s,a⟩) (show Part Γ y Y 0 from ⟨t,b⟩))
  have u := trans (sym (assoc (times x x) x y)) h
  exact (strictEq (addParts l r) u).enlarge le_rfl (by omega)

private theorem pairBranch {X Y s t : Num F}
    (a : Ref Γ (.equal (plus x s) X)) (b : Ref Γ (.equal (plus y t) Y))
    (p : Ref Γ (pair x y z)) :
    Deduction Γ (lt z (cap X Y)) 16 (Γ.length+208) := by
  have ax (u : Form F) : Eqn (u :: Γ) (plus x s) X 0 :=
    (Deduction.hyp (.there a)).enlarge (by decide) le_rfl
  have by' (u : Form F) : Eqn (u :: Γ) (plus y t) Y 0 :=
    (Deduction.hyp (.there b)).enlarge (by decide) le_rfl
  have pl : Deduction (lt x y :: Γ) (pair x y z) 0 0 := .hyp (.there p)
  have pr : Deduction ((lt x y).neg :: Γ) (pair x y z) 0 0 := .hyp (.there p)
  have l := boundLeft (z := z) (ax _) (by' _)
    ((pl.left.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) (by decide))
  have r := boundRight (z := z) (ax _) (by' _)
    ((pr.right.mp (.hyp .here)).enlarge (by change 4 ≤ 16; decide) (by decide))
  obtain ⟨u,ur,uh⟩ := l
  obtain ⟨v,vr,vh⟩ := r
  refine ⟨Proof.byCases (lt x y) u v, ?_, ?_⟩
  · simp only [Proof.byCases,rank]
    change max (max v.rank 2) (max (max u.rank 2) 5) ≤ 16
    omega
  · simp only [Proof.byCases,height]
    rw [List.length_cons] at uh vh
    omega

private abbrev value (i : Variable F Kind.num) : Num F := .fvar i

private theorem takeLt {q : Form F} (i j : Variable F Kind.num)
    (h : Ref Γ (lt (value i) (value j)))
    (body : Deduction (.equal (plus (value (.there i)) (succ (value .here))) (value (.there j)) ::
      liftHyps .num Γ) (q.weakenFree Kind.num) 16 d)
    (small : formulaRank q = 0) :
    Deduction Γ q 16 (d+4) := by
  let c := Formula.equal (plus (value (F := .num::F) (.there i)) (succ (value .here))) (value (.there j))
  apply (Deduction.exE (b := c) (.hyp h) body).enlarge
  · rw [small]; change 16 ≤ 16; decide
  · omega

private theorem pairFrom (i j k I J : Variable F Kind.num)
    (a : Ref Γ (lt (value i) (value I))) (b : Ref Γ (lt (value j) (value J)))
    (p : Ref Γ (pair (value i) (value j) (value k))) :
    Deduction Γ (lt (value k) (cap (value I) (value J))) 16 (Γ.length+224) := by
  let s : Form (.num :: F) :=
    .equal (plus (value (.there i)) (succ (value .here))) (value (.there I))
  let t : Form (.num :: .num :: F) :=
    .equal (plus (value (.there (.there j))) (succ (value .here))) (value (.there (.there J)))
  let Δ := s :: liftHyps .num Γ
  let Θ := t :: liftHyps .num Δ
  have up {G : Ctx} {Ξ : Assumptions G} {f : Form G} (r : Ref Ξ f) :
      Nonempty (Ref (liftHyps Kind.num Ξ) (f.weakenFree Kind.num)) := by
    induction r with
    | here => exact ⟨.here⟩
    | there _ ih => obtain ⟨r⟩ := ih; exact ⟨.there r⟩
  obtain ⟨b'⟩ := up b
  obtain ⟨p'⟩ := up p
  obtain ⟨p''⟩ := up (Ξ := Δ) (.there p')
  let w (u : Variable F Kind.num) : Num (.num :: .num :: F) := value (.there (.there u))
  have h := pairBranch (Γ := Θ) (x := w i) (y := w j) (z := w k) (X := w I) (Y := w J)
    (s := succ (value (.there .here))) (t := succ (value .here)) (.there .here) .here (.there p'')
  have m := takeLt (Γ := Δ) (q := lt (value (.there k)) (cap (value (.there I)) (value (.there J))))
    (.there j) (.there J) (.there b') h rfl
  apply (takeLt (q := lt (value k) (cap (value I) (value J))) i I a m rfl).enlarge le_rfl
  simp only [Θ,Δ,liftHyps,List.length_cons,List.length_map]; omega

private abbrev five : Ctx := [.num,.num,.num,.num,.num]

/-- Both arms of the pairing graph fit the same cap. The inputs to
the cap may strictly exceed the particular coordinates of this pair. -/
theorem pairBound {X Y : Num F} {r : Nat} (hx : Deduction Γ (lt x X) r d)
    (hy : Deduction Γ (lt y Y) r d) (p : Deduction Γ (pair x y z) r d) :
    Deduction Γ (lt z (cap X Y)) (max r 32) (max d Γ.length + 256) := by
  let i : Variable five Kind.num := .here
  let j : Variable five Kind.num := .there .here
  let k : Variable five Kind.num := .there (.there .here)
  let I : Variable five Kind.num := .there (.there (.there .here))
  let J : Variable five Kind.num := .there (.there (.there (.there .here)))
  let Δ := [pair (value i) (value j) (value k), lt (value j) (value J), lt (value i) (value I)]
  have h := pairFrom (Γ := Δ) i j k I J (.there (.there .here)) (.there .here) .here
  let σ : Actual five F :=
    VariableSubstitution.cons x (VariableSubstitution.cons y (seq3 z X Y))
  have u : Deduction Γ ((lt x X).imp ((lt y Y).imp ((pair x y z).imp (lt z (cap X Y))))) 16
      (231 + Γ.length) := inst σ (p := (lt (value i) (value I)).imp ((lt (value j) (value J)).imp
        ((pair (value i) (value j) (value k)).imp (lt (value k) (cap (value I) (value J))))))
        h.intro.intro.intro
  exact (((u.mp hx).mp hy).mp p).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
