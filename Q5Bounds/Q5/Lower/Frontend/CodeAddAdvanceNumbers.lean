import Q5Bounds.Q5.Lower.Frontend.CodeAddSeed

/-! # Successor and the number predicate at the arithmetic rank

The projected successor of x in an arbitrary inductive set coincides with
any prescribed successor by extensionality. This is the successor part of
the argument in CodeNumeralGround, kept within the rank of the seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
abbrev induct (i : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet i

theorem successorTest (s : Pf Γ (successor a b) 256) (c : Fin n) :
    Pf Γ ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a))) 282 ∧
    Pf Γ ((orF (.mem c a) (.eq c a)).imp (.mem c b)) 282 := by
  have k := (s.allE c).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have g : Pf Γ (andF ((HF.Formula.mem c b).imp (orF (.mem c a) (.eq c a)))
      ((orF (.mem c a) (.eq c a)).imp (.mem c b))) 258 := k
  exact ⟨g.left (of_decide_eq_true rfl),g.right (of_decide_eq_true rfl)⟩

theorem selfMember (E : Env Γ) (s : Pf Γ (successor a b) 256) :
    Pf Γ (.mem a b) 512 := by
  have r : Pf Γ (orF (.mem a a) (.eq a a)) 4 := by
    have k := (E.push ((HF.Formula.mem a a).imp .bot)).refl a
    exact k.impI.enlarge (max_le le_rfl (by change 32 ≤ K; decide)) le_rfl
  exact pad (ap (successorTest s a).2 r) (by decide)

private theorem succIncl (t : Pf Γ (successor x a) 24)
    (u : Pf Γ (successor x b) 24) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 300 := by
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have l := extra w (successorTest (pad t (by decide)) y).1
  have r := extra w (successorTest (pad u (by decide)) y).2
  exact (ap r (ap l m)).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

theorem sameSucc (s : Env Γ) (l : Pf Γ (successor x a) 24)
    (r : Pf Γ (successor x b) 24) : Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (successor x.succ a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (successor x.succ b.succ) 24 := r.subst Fin.succ
  have both := (succIncl l' r' 0).andI (succIncl r' l' 0) (of_decide_eq_true rfl)
  have e : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp s.ext
  exact (((e.allE a).allE b).mp both.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem nextMember (t : Pf Γ (number a) 512) (k : Pf Γ (induct x) 0) :
    Pf Γ (ex (andF (successor a.succ 0) (.mem 0 x.succ))) 516 := by
  have g : Pf Γ ((induct x).imp (.mem a x)) 514 :=
    (t.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have step := k.right (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem a x).imp
      (ex (andF (successor a.succ 0) (.mem 0 x.succ)))) 26 :=
    (step.allE a).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap u (ap g k)

theorem isSuccNumber (s : Env Γ) (t : Pf Γ (number x) 512)
    (g : Pf Γ (successor x a) 24) : Pf Γ (number a) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u := (s.next Q).next P
  have g' : Pf D (successor x.succ.succ a.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q g)
  have l := sameSucc u (p.left (of_decide_eq_true rfl)) g'
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.mem l (u.refl 1)) (p.right (of_decide_eq_true rfl))
  have v := nextMember (a:=x.succ) (AddSeed.raise Q t) k
  have b := v.exE (q:=.mem a.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
