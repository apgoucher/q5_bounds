import Q5Bounds.Q5.Lower.Frontend.CodeComponent
import Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder

/-! # Hereditary numerals at readout

A literal member of ν(n+1) has the form ν(m) with m < n+1. Cancelling
one successor gives m ≤ n, so downward closure at the input supplies
its guard. The only use of induction on names is in downward closure.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

namespace Calibrate
open Root (Num succ plus zero)
open private Q5Bounds.Frontend.CodeInduction.Root.Eqn
  Q5Bounds.Frontend.CodeInduction.Root.trans
  Q5Bounds.Frontend.CodeInduction.Root.sym
  Q5Bounds.Frontend.CodeInduction.Root.addSucc from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Q5Bounds.Frontend.CodeInduction.Root.cancel
  Q5Bounds.Frontend.CodeInduction.Root.conflict
  Q5Bounds.Frontend.CodeInduction.Root.nonzero from Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder
open private Q5Bounds.Frontend.CodeInduction.Root.leOfAdd from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open Q5Bounds.Frontend.CodeInduction.Root (Eqn trans sym addSucc cancel conflict nonzero leOfAdd)

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

private theorem strip (i : Variable F Kind.num) (t y : Num F)
    (h : Ref Γ (.equal (plus (number i) (succ t)) y)) :
    Eqn Γ (succ (plus (number i) t)) y 6 := by
  have a : Eqn Γ (plus (number i) (succ t)) y 0 := (Deduction.hyp h).enlarge (by decide) le_rfl
  exact (trans (sym (addSucc _ _)) a).enlarge le_rfl (by decide)

private theorem upTo (i j : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) (succ (number j))) 4 1) :
    Deduction Γ (Numeric.upTo i j) 16 (Γ.length + 40) := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) (succ (number (.there j)))
  let Δ := p :: liftHyps .num Γ
  have a := strip (Γ:=Δ) (.there i) top (succ (number (.there j))) .here
  have b := leOfAdd (.there i) (.there j) top (cancel a)
  apply (Deduction.exE (b:=p) (q:=Numeric.upTo i j) h b).enlarge
  · change 16 ≤ 16; decide
  · simp only [Δ,liftHyps,List.length_cons,List.length_map]
    omega

private theorem empty (i : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) zero) 4 1) :
    Deduction Γ (guard (name i)) 16 14 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) zero
  let Δ := p :: liftHyps .num Γ
  have a := strip (Γ:=Δ) (.there i) top zero .here
  have b := conflict rfl a (nonzero _)
  obtain ⟨u,r,s⟩ := b
  have c : Deduction Δ (guard (name (.there i))) 16 9 := by
    refine ⟨u.falseE,?_,?_⟩
    · change max u.rank 13 ≤ 16; omega
    · change max u.height 0 + 1 ≤ 9
      omega
  apply (Deduction.exE (b:=p) (q:=guard (name i)) h c).enlarge
  · change 16 ≤ 16; decide
  · decide

open private Q5Bounds.Frontend.CodeInduction.Numeric.shift
  from Q5Bounds.Q5.Lower.Frontend.CodeAll

/-- Specialise the numeral axiom before choosing a representative for
the arbitrary member. -/
private def edge (n : Num F) : Form (.raw::F) :=
  member top (nu (n.weakenFree Kind.raw))

private abbrev fiber (n : Num F) : Form (.num::.raw::F) :=
  (Formula.equal (.fvar (.there .here)) (name .here)).conj
    (numLess top ((n.weakenFree Kind.raw).weakenFree Kind.num))

private abbrev inner (Γ : Assumptions F) (n : Num F) :=
  fiber n :: liftHyps .num (edge n :: liftHyps .raw Γ)

private def point : Option (Variable F Kind.num) → Num F
  | none => zero
  | some i => succ (number i)

private theorem special (j : Option (Variable F Kind.num)) (f : Ref Γ (numeralLaw F))
    (u : Variable F Kind.raw) :
    Deduction Γ ((member (.fvar u) (nu (point j))).iff
      (numeralMembers (.fvar u) (point j))) 7 2 := by
  cases j with
  | none => exact ((Deduction.hyp f).allEBound (.fvar u)).allEBound zero
  | some i => exact ((Deduction.hyp f).allEBound (.fvar u)).allEBound (succ (number i))

private theorem forward {p q : Form F} (s : Deduction Γ (p.iff q) 7 2)
    (h : Ref Γ p) (hp : formulaRank p = 0) (hq : formulaRank q = 0) : Deduction Γ q 7 4 := by
  obtain ⟨w,wr,wh⟩ := s
  refine ⟨w.forward.mp (.hyp h),?_,?_⟩
  · simp only [Proof.rank,rank_forward,formulaRank,hp,hq]
    omega
  · simp only [Proof.height,height_forward]
    omega

private theorem child (n : Num F) (j : Option (Variable F Kind.num)) (e : n = point j) (N : Ref Γ (numeralLaw F))
    (a : Deduction (inner Γ n) (guard (name .here)) (2*F.length + 160)
       (2*F.length + Γ.length + 160)) :
    Deduction (edge n :: liftHyps .raw Γ) (guard top) (2*F.length+160)
      (2*F.length + Γ.length+170) := by
  let E := edge n :: liftHyps .raw Γ
  have f : Ref E (numeralLaw _) := .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift _ N)
  have s : Deduction E ((edge n).iff (numeralMembers top (n.weakenFree Kind.raw))) 7 2 :=
    by
      subst n
      cases j with
      | none => exact special none f .here
      | some i => exact special (some (.there i)) f .here
  have hit : Deduction E ((fiber n).existsFreeTop Kind.num) 7 4 := forward s .here rfl rfl
  have i : Deduction (inner Γ n) (fiber n) 0 0 := .hyp .here
  let t : Raw (.num::.raw::F) := .fvar (.there .here)
  have rr : Deduction (inner Γ n) (.equal t t) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction (inner Γ n) (.equal (name .here) t) 4 3 :=
    i.left.eqSubstBound (.equal (.bvar .here) (.fvar (.there .here))) rr
  have h := e.eqSubstBound (H _).abstractFreeTop a
  apply (Deduction.exE (b:=fiber n) (q:=guard top) hit h).enlarge
  · change max 7 (max (max (2*F.length+160) (max 4 15)) 16) ≤ _
    omega
  · omega

private theorem assemble (n : Num F) (j : Option (Variable F Kind.num)) (e : n = point j) (N : Ref Γ (numeralLaw F))
    (a : Deduction (inner Γ n) (guard (name .here)) (2*F.length + 160)
       (2*F.length + Γ.length + 160)) :
    Deduction Γ (guard (nu n)) (2*F.length+160) (2*F.length+Γ.length+180) := by
  have m := Deduction.allI (Deduction.intro (child n j e N a))
  have p := Deduction.allI (Deduction.intro (makeGuard_cost (Γ:=Γ)))
  have use : Deduction Γ (((children (H F)).imp (H F)).instantiateFreeTop (nu n)) 32 27 := by
    apply (Deduction.allE (b:=(children (H F)).imp (H F)) p (nu n)).enlarge
    · simp only [formulaRank,rank_children,H,rank_guard]; decide
    · decide
  have step : Deduction Γ ((children (H F)).instantiateFreeTop (nu n))
      (2*F.length + 160) (2*F.length + Γ.length + 172) := by
    have hm := m.enlarge (show max (max (2*F.length+160) 13) 15 ≤ 2*F.length+160 by omega) le_rfl
    have eq : (children (H F)).instantiateFreeTop (nu n) = ((edge n).imp (guard top)).forallFreeTop Kind.raw := by rw [e]; cases j <;> rfl
    rw [eq]; exact hm
  have eq : (H F).instantiateFreeTop (nu n) = guard (nu n) := by rw [e]; cases j <;> rfl
  rw [← eq]
  apply (Deduction.mp (p:=(children (H F)).instantiateFreeTop (nu n))
      (q:=(H F).instantiateFreeTop (nu n)) use step).enlarge
  · omega
  · omega

/-- The empty numeral has no possible counterexample to progress. -/
theorem guard_zero (N : Ref Γ (numeralLaw F)) :
    Deduction Γ (guard (nu zero)) (2*F.length+160) (2*F.length+Γ.length+180) := by
  apply assemble zero none rfl N
  have p : Deduction (inner Γ zero) (fiber zero) 0 0 := .hyp .here
  have lo : Deduction (inner Γ zero) (numLess (number .here) zero) 4 1 :=
    p.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  exact (empty .here lo).enlarge (by omega) (by omega)

/-- An arbitrary guarded numerical variable can be used one step further.
Neither its value nor a standardness hypothesis enters the proof. -/
theorem guard_succ (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (g : Ref Γ (guard (name i))) :
    Deduction Γ (guard (nu (succ (number i)))) (2*F.length+160) (2*F.length+Γ.length+180) := by
  apply assemble _ (some i) rfl N
  let n := succ (number i)
  let E := inner Γ n
  have N' : Ref E (numeralLaw _) :=
    .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .num
      (.there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .raw N)))
  have g' : Ref E (guard (name (.there (.there i)))) :=
    .there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .num
      (.there (Q5Bounds.Frontend.CodeInduction.Numeric.shift .raw g)))
  have p : Deduction E (fiber n) 0 0 := .hyp .here
  have lo : Deduction E (numLess (number .here) (succ (number (.there (.there i))))) 4 1 :=
    p.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  apply (Numeric.guardedRoot .here (.there (.there i)) N' g' (upTo _ _ lo)).enlarge
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons, E, inner, liftHyps, List.length_map]; omega

end Calibrate
end Q5Bounds.Frontend.CodeInduction
end
