import Q5Bounds.Q5.Lower.Frontend.CodeComponent

/-! Enumeration of successive square shells. In the first half the
offset plus a positive remainder gives the side length. In the second
half that remainder may be zero. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open private Eqn sym trans liftLeft liftRight liftSucc addZero addSucc zeroAdd succAdd
  comm assoc mulRight mulLeft mulZero mulSucc addMul inst inductionAt seq1 seq3 S Z A M U V N
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private hasPred predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent

variable {F : Ctx} {Γ : Assumptions F} {d e : Nat}
namespace Shell

def lower {B F : Ctx} (n k i j : N B F) : Formula language B F :=
  .conj (.equal (A (M k k) i) n) (.equal (A i (S j)) k)

def upper {B F : Ctx} (n k i j : N B F) : Formula language B F :=
  .conj (.equal (A (A (M k k) k) i) n) (.equal (A i j) k)

def slot {B F : Ctx} (n k i j : N B F) : Formula language B F :=
  (lower n k i j).disj (upper n k i j)

def covers (n : Num F) : Form F :=
  .existsE .num (.existsE .num (.existsE .num
    (slot (((n.weakenBound Kind.num).weakenBound Kind.num).weakenBound Kind.num)
      (.bvar (.there (.there .here))) V U)))

private abbrev four : Ctx := [.num,.num,.num,.num]
private abbrev v (i : Variable F Kind.num) : Num F := .fvar i

private theorem enclose {n k i j : Num F} (h : Deduction Γ (slot n k i j) 16 d) :
    Deduction Γ (covers n) 16 (max d (Γ.length + 8) + 1) := by
  let x : Num four := v .here
  let y : Num four := v (.there .here)
  let z : Num four := v (.there (.there .here))
  let w : Num four := v (.there (.there (.there .here)))
  have a : Deduction [] ((slot x y z w).imp (covers x)) 16 4 := by
    apply Deduction.intro (k := 16)
    apply Deduction.exIBound (k := 16) _ y
    apply Deduction.exIBound (k := 16) _ z
    apply Deduction.exIBound (k := 16) _ w
    exact (Deduction.hyp .here).enlarge (by decide) le_rfl
  let σ : Actual four F := VariableSubstitution.cons n (seq3 k i j)
  have g : Deduction Γ ((slot n k i j).imp (covers n)) 16 (4+1+Γ.length) := by
    have r := inst (Γ := Γ) σ a
    simpa [slot,covers,lower,upper,x,y,z,w,v,σ,seq3,VariableSubstitution.cons,
      Formula.substituteFree,Substitution.free_map,Formula.substitute,Formula.substituteMapped,
      FirstOrder.Term.substituteMapped,Arguments.substituteMapped,VariableSubstitution.weakenBound]
      using! r
  exact (g.mp h).enlarge le_rfl (by omega)

private theorem low {n k i j : Num F}
    (f : Eqn Γ (plus (times k k) i) n d)
    (g : Eqn Γ (plus i (succ j)) k e) :
    Deduction Γ (covers n) 16 (max (max d e) Γ.length + 16) := by
  have c : Deduction Γ (lower n k i j) 16 (max e (d+1)+1) := f.andI g
  obtain ⟨p,r,h⟩ := c
  have u : Deduction Γ (slot n k i j) 16 (max e (d+1)+2) := by
    refine ⟨p.orL,?_,?_⟩
    · simp only [Proof.orL,Proof.rank]; change max p.rank 2 ≤ 16; omega
    · simp only [Proof.orL,Proof.height]; omega
  exact (enclose u).enlarge le_rfl (by omega)

private theorem high {n k i j : Num F}
    (f : Eqn Γ (plus (plus (times k k) k) i) n d)
    (g : Eqn Γ (plus i j) k e) :
    Deduction Γ (covers n) 16 (max (max d e) Γ.length + 16) := by
  have c : Deduction Γ (upper n k i j) 16 (max e (d+1)+1) := f.andI g
  obtain ⟨p,r,h⟩ := c
  have u : Deduction Γ (slot n k i j) 16 (max e (d+1)+2) := by
    refine ⟨p.orR,?_,?_⟩
    · simp only [Proof.orR,Proof.rank]; change max p.rank 2 ≤ 16; omega
    · simp only [Proof.orR,Proof.height]; omega
  exact (enclose u).enlarge le_rfl (by omega)

private theorem oneMul (k : Num F) : Eqn Γ (times (succ zero) k) k (Γ.length+30) := by
  let x : Num [.num] := v .here
  have a : Eqn [] (times (succ zero) x) x (20+9) := by
    apply inductionAt (G := []) (by simp) (by decide)
    · exact (mulZero (succ zero)).enlarge le_rfl (by decide)
    · let t := times (succ zero) x
      have ih : Eqn [.equal t x] t x 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
      have s := trans (addSucc t zero) (liftSucc (trans (addZero t) ih))
      exact (trans (mulSucc (succ zero) x) s).enlarge le_rfl (by decide)
  exact (inst (seq1 k) a).enlarge le_rfl (by omega)

private theorem square (k : Num F) :
    Eqn Γ (times (succ k) (succ k)) (succ (plus (plus (times k k) k) k)) (Γ.length+110) := by
  have n := trans (Γ := Γ) (addSucc k zero) (liftSucc (addZero k))
  have m := trans (mulLeft k (sym n)) (trans (addMul k (succ zero) k)
    (liftRight (times k k) (oneMul k)))
  have h := trans (mulSucc (succ k) k) (trans (liftLeft (succ k) m)
    (addSucc (plus (times k k) k) k))
  exact h.enlarge le_rfl (by omega)

variable {n k i j : Num F}

private theorem corner (f : Eqn Γ (plus (times k k) i) n d)
    (g : Eqn Γ (plus i (succ zero)) k e) :
    Deduction Γ (covers (succ n)) 16 (max (max d e) Γ.length + 180) := by
  have eq := trans (sym g) (trans (addSucc i zero) (liftSucc (addZero i)))
  have r := trans (addZero (plus (times k k) k)) (trans (liftRight (times k k) eq)
    (trans (addSucc (times k k) i) (liftSucc f)))
  exact (high r (zeroAdd k)).enlarge le_rfl (by omega)

private theorem endRow (f : Eqn Γ (plus (plus (times k k) k) i) n d)
    (g : Eqn Γ (plus i zero) k e) :
    Deduction Γ (covers (succ n)) 16 (max (max d e) Γ.length + 180) := by
  have eq := trans (sym g) (addZero i)
  have h := trans (liftRight (plus (times k k) k) eq) f
  have r := trans (addZero (times (succ k) (succ k))) (trans (square k) (liftSucc h))
  exact (low r (zeroAdd (succ k))).enlarge le_rfl (by omega)

private theorem next (x y : Num F) (a : Eqn Γ (plus x (succ y)) k d) :
    Eqn Γ (plus (succ x) y) k (max d Γ.length + 40) :=
  (trans (succAdd x y) (trans (sym (addSucc x y)) a)).enlarge le_rfl (by omega)

private theorem advancing (n k i j : Num F)
    (z : Eqn Γ j zero 0) (f : Ref Γ (slot n k i j)) :
    Deduction Γ (covers (succ n)) 16 (Γ.length+240) := by
  have l : Deduction (lower n k i j :: Γ) (covers (succ n)) 16 (Γ.length + 220) := by
    have a : Deduction (lower n k i j :: Γ) (lower n k i j) 0 0 := .hyp .here
    have b : Eqn (lower n k i j :: Γ) (plus i (succ j)) k 1 := a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
    have c := trans (liftRight i (liftSucc (sym (z.weaken (lower n k i j))))) b
    have e : Eqn (lower n k i j :: Γ) (plus (times k k) i) n 1 := a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
    exact (corner e c).enlarge le_rfl (by rw [List.length_cons]; omega)
  have u : Deduction (upper n k i j :: Γ) (covers (succ n)) 16 (Γ.length + 220) := by
    have a : Deduction (upper n k i j :: Γ) (upper n k i j) 0 0 := .hyp .here
    have b : Eqn (upper n k i j :: Γ) (plus i j) k 1 := a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
    have c := trans (liftRight i (sym (z.weaken (upper n k i j)))) b
    have e : Eqn (upper n k i j :: Γ) (plus (plus (times k k) k) i) n 1 := a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
    exact (endRow e c).enlarge le_rfl (by rw [List.length_cons]; omega)
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨(Proof.hyp f).orE a b,?_,?_⟩
  · simp only [orE,Proof.rank]
    change max 0 (max (max b.rank 2) (max (max a.rank 2) 6)) ≤ 16
    omega
  · simp only [orE,height]; omega

private theorem advancingPos (n k i j s : Num F)
    (z : Eqn Γ j (succ s) 0) (f : Ref Γ (slot n k i j)) :
    Deduction Γ (covers (succ n)) 16 (Γ.length+240) := by
  have l : Deduction (lower n k i j :: Γ) (covers (succ n)) 16 (Γ.length + 220) := by
    have a : Deduction (lower n k i j :: Γ) (lower n k i j) 0 0 := .hyp .here
    have b : Eqn (lower n k i j :: Γ) (plus i (succ j)) k 1 := a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
    have c := trans (liftRight i (liftSucc (sym (z.weaken (lower n k i j))))) b
    have e : Eqn (lower n k i j :: Γ) (plus (times k k) i) n 1 := a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
    exact (low (trans (addSucc _ i) (liftSucc e)) (next i (succ s) c)).enlarge le_rfl
      (by rw [List.length_cons]; omega)
  have u : Deduction (upper n k i j :: Γ) (covers (succ n)) 16 (Γ.length + 220) := by
    have a : Deduction (upper n k i j :: Γ) (upper n k i j) 0 0 := .hyp .here
    have b : Eqn (upper n k i j :: Γ) (plus i j) k 1 := a.right.enlarge (by change 2 ≤ 16; decide) le_rfl
    have c := trans (liftRight i (sym (z.weaken (upper n k i j)))) b
    have e : Eqn (upper n k i j :: Γ) (plus (plus (times k k) k) i) n 1 := a.left.enlarge (by change 2 ≤ 16; decide) le_rfl
    exact (high (trans (addSucc _ i) (liftSucc e)) (next i s c)).enlarge le_rfl
      (by rw [List.length_cons]; omega)
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨(Proof.hyp f).orE a b,?_,?_⟩
  · simp only [orE,Proof.rank]
    change max 0 (max (max b.rank 2) (max (max a.rank 2) 6)) ≤ 16
    omega
  · simp only [orE,height]; omega

theorem advance (n k i j : Variable F Kind.num)
    (f : Ref Γ (slot (v n) (v k) (v i) (v j))) :
    Deduction Γ (covers (succ (v n))) 16 (Γ.length + 260) := by
  have l := advancing (v n) (v k) (v i) (v j)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl) (.there f)
  let c : Form (.num::F) := .equal (v (.there j)) (succ (v .here))
  let q := covers (succ (v n))
  have h : Deduction (c :: liftHyps .num (hasPred j :: Γ))
      (q.weakenFree Kind.num) 16 ((c :: liftHyps .num (hasPred j :: Γ)).length + 240) :=
    advancingPos (v (.there n)) (v (.there k)) (v (.there i)) (v (.there j)) (v .here)
      ((Deduction.hyp .here).enlarge (by decide) le_rfl)
      (.there (.there (by
        have g : Ref (liftHyps .num Γ)
            ((slot (v n) (v k) (v i) (v j)).weakenFree Kind.num) := by
          clear l
          generalize slot (v n) (v k) (v i) (v j) = p at f ⊢
          induction f with
          | here => exact .here
          | there _ ih => exact .there ih
        exact g)))
  have u : Deduction (hasPred j :: Γ) q 16 (Γ.length+246) := by
    apply (Deduction.exE (b := c) (q := q) (.hyp .here) h).enlarge
    · change 16 ≤ 16; decide
    · simp only [liftHyps,List.length_cons,List.length_map]
      omega
  obtain ⟨p,pr,ph⟩ := predecessor (Γ := Γ) j
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := u
  refine ⟨p.orE a b,?_,?_⟩
  · simp only [orE,Proof.rank]
    change max p.rank (max (max b.rank 2) (max (max a.rank 2) 6)) ≤ 16
    omega
  · rw [List.length_cons] at ah
    simp only [orE,height]; omega

private theorem openEx {b : Formula language [.num] F} {q : Form F}
    (small : formulaRank b = 0) (out : formulaRank q = 0)
    (body : Deduction (b.openBoundTop Kind.num :: liftHyps .num (.existsE .num b :: Γ))
      (q.weakenFree Kind.num) 16 d) :
    Deduction (.existsE .num b :: Γ) q 16 (d+4) := by
  obtain ⟨p,r,h⟩ := body
  let t : Proof (.existsE .num b :: Γ) (.existsE .num b) := .hyp .here
  refine ⟨t.exEBound p,?_,?_⟩
  · rw [rank_exEBound,small,out]; change max 0 (max p.rank 5) ≤ 16; omega
  · rw [height_exEBound]; change max 0 (p.height+3) + 1 ≤ _; omega

private theorem finish (n k i j : Variable F Kind.num) (f : Ref Γ (slot (v n) (v k) (v i) (v j)))
    (le : Γ.length + 260 ≤ d) : Deduction Γ (covers (succ (v n))) 16 d :=
  (advance n k i j f).enlarge le_rfl le

theorem step (n : Variable F Kind.num) :
    Deduction (covers (v n) :: Γ) (covers (succ (v n))) 16 (Γ.length + 280) := by
  refine openEx (d := Γ.length+276) ?_ ?_ ?_
  · rfl
  · rfl
  refine openEx (d := Γ.length+272) ?_ ?_ ?_
  · rfl
  · rfl
  refine openEx (d := Γ.length+268) ?_ ?_ ?_
  · rfl
  · rfl
  refine finish (.there (.there (.there n))) (.there (.there .here))
      (.there .here) .here .here ?_
  simp only [List.length_cons,liftHyps,List.length_map]
  omega

theorem all (x : Num F) : Deduction Γ (covers x) 16 (Γ.length + 300) := by
  let n : Num [.num] := v .here
  let p := covers n
  have ar : Arithmetic p := by
    simp only [p,covers,slot,lower,upper,Arithmetic]
    repeat' first | exact rfl | apply And.intro
  have base : Deduction (K := []) [] (covers zero) 16 280 := by
    have a := trans (F := []) (Γ := []) (addZero (times zero zero)) (mulZero zero)
    exact (high (trans (addZero _) a) (addZero zero)).enlarge le_rfl (by decide)
  obtain ⟨u,ur,uh⟩ := base
  obtain ⟨w,wr,wh⟩ := step (F := [.num]) (Γ := []) .here
  let s := Proof.paInduction (Γ := []) p (by simp) ar u w
  have c : Deduction [] p 16 290 := by
    refine ⟨Proof.allEHere (p := p) (s.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      exact max_le ((rank_paInduction p (by simp) ar u w).trans
        (max_le (max_le ur wr) (show 0 + max 8 (2 * 0 + 6) ≤ 16 by decide)))
        (show 0 + 3 ≤ 16 by decide)
    · erw [height_allEHere,height_lift,height_paInduction,List.length_nil]
      apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
      · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right wh 2)
          (Nat.add_le_add_right uh 1)).trans (by decide))
      · decide
  have r := inst (Γ := Γ) (seq1 x) c
  simpa [p,covers,slot,lower,upper,n,v,seq1,VariableSubstitution.cons,
    Formula.substituteFree,Substitution.free_map,Formula.substitute,Formula.substituteMapped,
    FirstOrder.Term.substituteMapped,Arguments.substituteMapped,VariableSubstitution.weakenBound]
    using! r.enlarge le_rfl (show 290+1+Γ.length ≤ Γ.length+300 by omega)

end Shell
end Q5Bounds.Frontend.CodeInduction.Root
