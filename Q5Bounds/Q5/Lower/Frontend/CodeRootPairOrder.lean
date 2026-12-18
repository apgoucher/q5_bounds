import Q5Bounds.Q5.Lower.Frontend.CodeRootChoose

/-! # The order comparison on the second half of a square shell

All order reasoning here generates numerical proofs in the frontend.
The induction that rules out a positive increment returning to its
starting point has just one free numerical parameter.
-/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open private Eqn sym trans liftLeft liftSucc succAdd addSucc assoc inst seq1 seq2 seq3 S Z U V
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic

variable {F : Ctx} {Γ : Assumptions F} {x y z : Num F} {d e : Nat}

private theorem conflict {p : Form F} (hp : formulaRank p = 0)
    (h : Deduction Γ p 16 d) (g : Deduction Γ p.neg 16 e) :
    Deduction Γ .falsum 16 (max d e + 2) := by
  obtain ⟨a,ar,ah⟩ := h
  obtain ⟨b,br,bh⟩ := g
  refine ⟨.contradiction a b,?_,?_⟩
  · rw [rank_contradiction]
    exact max_le br (max_le ar (by simp only [formulaRank,hp]; decide))
  · rw [height_contradiction]
    omega

private theorem refute {p : Form F} (hp : formulaRank p = 0)
    (h : Deduction (p :: Γ) .falsum 16 d) :
    Deduction Γ p.neg 16 (d + 2) := by
  obtain ⟨a,ar,ah⟩ := h
  refine ⟨.notI a,?_,?_⟩
  · simp only [notI,rank,formulaRank,hp]
    omega
  · simp only [notI,height]; omega

private theorem nonzero (x : Num F) :
    Deduction Γ (Formula.equal (succ x) zero).neg 16 1 := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .nonzero)
  have a : Deduction Γ (.forallE .num (.neg (.equal (S U) Z))) 3 0 := by
    cases F <;> exact ⟨p,le_rfl,le_rfl⟩
  exact (a.allEBound x).enlarge (show 4 ≤ 16 by decide) le_rfl

private theorem cancel (h : Eqn Γ (succ x) (succ y) d) :
    Eqn Γ x y (max d 2 + 1) := by
  let p := Proof.theory (Γ := Γ) (ScopeArithmetic.numberLeaf .injective)
  have a : Deduction Γ (.forallE .num (.forallE .num
      ((Formula.equal (S V) (S U)).imp (.equal V U)))) 6 0 := by
    cases F <;> exact ⟨p,le_rfl,le_rfl⟩
  let t := x.weakenBound Kind.num
  have b : Deduction Γ (.forallE .num ((Formula.equal (S t) (S U)).imp
      (.equal t U))) 7 1 := a.allEBound x
  have c : Deduction Γ ((Formula.equal (succ x) (succ y)).imp (.equal x y)) 16 2 := by
    have g : Deduction Γ ((Formula.equal (succ (t.instantiateTop y)) (succ y)).imp
        (.equal (t.instantiateTop y) y)) 16 2 :=
      (b.allEBound y).enlarge (show 7 ≤ 16 by decide) le_rfl
    simpa [t] using! g
  exact c.mp h

private def fixed (x y : Num F) := Formula.equal (succ (plus x y)) x

private theorem noNext (x y : Num F) :
    Deduction [(fixed x y).neg] (fixed (succ x) y).neg 16 40 := by
  let Δ := [fixed (succ x) y, (fixed x y).neg]
  have h : Eqn Δ (succ (plus (succ x) y)) (succ x) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have g : Deduction Δ (fixed x y).neg 16 0 :=
    (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have r : Eqn Δ (succ (plus x y)) x 30 :=
    (trans (sym (succAdd x y)) (cancel h)).enlarge le_rfl
      (by simp only [Δ,List.length_cons,List.length_nil]; decide)
  exact (refute rfl (conflict rfl r g)).enlarge le_rfl (by decide)

/-- A positive difference never gives equality, also at nonstandard numbers. -/
theorem notFixed (x y : Num F) :
    Deduction Γ (Formula.equal (succ (plus x y)) x).neg 16 (Γ.length + 52) := by
  let n : Num [.num,.num] := .fvar .here
  let t : Num [.num,.num] := .fvar (.there .here)
  let p := (fixed n t).neg
  have ar : Arithmetic p := rfl
  have a := nonzero (Γ := []) (plus zero (.fvar .here : Num [.num]))
  obtain ⟨u,ur,uh⟩ := a
  obtain ⟨w,wr,wh⟩ := noNext n t
  let s := Proof.paInduction (F := [.num]) (Γ := []) p (by simp) ar u w
  have c : Deduction [] p 16 50 := by
    refine ⟨Proof.allEHere (p := p) (s.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      exact max_le ((rank_paInduction p (by simp) ar u w).trans
        (max_le (max_le ur wr) (show 1 + max 8 (2 * 1 + 6) ≤ 16 by decide)))
        (show 1 + 3 ≤ 16 by decide)
    · erw [height_allEHere,height_lift,height_paInduction,List.length_nil]
      apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
      · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right wh 2)
          (Nat.add_le_add_right uh 1)).trans (by decide))
      · decide
  exact (inst (seq2 x y) c).enlarge le_rfl (by omega)

private theorem loop (w : Num F)
    (first : Eqn Γ (plus x y) z d) (second : Eqn Γ (plus z (succ w)) x 0) :
    Deduction Γ .falsum 16 (max d Γ.length + 64) := by
  have e := trans (liftLeft (succ w) first) second
  have b := trans (liftSucc (sym (assoc x y w))) (trans (sym (addSucc (plus x y) w)) e)
  exact (conflict rfl b (notFixed x (plus y w))).enlarge le_rfl (by omega)

private abbrev v (i : Variable F Kind.num) : Num F := .fvar i

/-- The equation in the upper shell gives the negative comparison
needed to open the second arm of the square pairing formula. -/
theorem noReverseVar (i j k : Variable F Kind.num)
    (a : Deduction Γ (Formula.equal (plus (v i) (v j)) (v k)) 16 d) :
    Deduction Γ (lt (v k) (v i)).neg 16 (max d Γ.length + 80) := by
  let claim := lt (v k) (v i)
  let fresh := Formula.equal
    (plus (v (.there k)) (succ (v .here))) (v (F := .num :: F) (.there i))
  let Δ := fresh :: liftHyps .num (claim :: Γ)
  have eq : Eqn Δ (plus (v (.there k)) (succ (v .here))) (v (.there i)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have old : Eqn Δ (plus (v (.there i)) (v (.there j))) (v (.there k)) (d+3) :=
    ((a.weaken claim).lift .num).weaken fresh
  obtain ⟨bad,br,bh⟩ := loop (v .here) old eq
  let intro : Proof (claim :: Γ) (lt (v k) (v i)) := .hyp .here
  have impossible : Deduction (claim :: Γ) .falsum 16 (max d Γ.length + 78) := by
    refine ⟨intro.exEBound (q := .falsum) bad,?_,?_⟩
    · erw [rank_exEBound]; change max 0 (max bad.rank 5) ≤ 16; omega
    · erw [height_exEBound]
      change max 0 (bad.height+3) + 1 ≤ _
      apply Nat.succ_le_succ
      apply max_le (Nat.zero_le _)
      exact (Nat.add_le_add_right bh 3).trans (by
        simp only [Δ,List.length_cons,liftHyps,List.length_map]
        omega)
  exact refute rfl impossible

theorem noReverse (a : Deduction Γ (Formula.equal (plus x y) z) 16 d) :
    Deduction Γ (lt z x).neg 16 (max d (Γ.length + 84) + 1) := by
  let i : Variable [.num,.num,.num] Kind.num := .here
  let j : Variable [.num,.num,.num] Kind.num := .there .here
  let k : Variable [.num,.num,.num] Kind.num := .there (.there .here)
  let q := Formula.equal (plus (v i) (v j)) (v k)
  have e : Deduction [q] (lt (v k) (v i)).neg 16 81 :=
    noReverseVar i j k ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  have b : Deduction Γ ((Formula.equal (plus x y) z).imp (lt z x).neg) 16 (83+Γ.length) := by
    have r := inst (Γ := Γ) (seq3 x y z) (p := q.imp (lt (v k) (v i)).neg) e.intro
    simpa [q,i,j,k,v,seq3,seq2,seq1,lt,plus,VariableSubstitution.cons,
      Formula.substituteFree,Substitution.free_map,Formula.substitute,Formula.substituteMapped,
      FirstOrder.Term.substituteMapped,Arguments.substituteMapped,VariableSubstitution.weakenBound]
      using! r
  exact (b.mp a).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.CodeInduction.Root
