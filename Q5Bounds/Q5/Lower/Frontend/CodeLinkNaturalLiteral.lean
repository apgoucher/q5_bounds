import Q5Bounds.Q5.Lower.Frontend.CodeCalibrate

/-! # Literal members of numerical names

The numeral axiom identifies every member with a smaller numeral.
Cancelling one successor separates the old members from the new one.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Literal
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open Root (Num succ plus zero)
open Proof
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Calibrate.upTo Calibrate.strip Calibrate.forward from Q5Bounds.Q5.Lower.Frontend.CodeCalibrate
open private Q5Bounds.Frontend.CodeInduction.Root.lessOfAdd
  Q5Bounds.Frontend.CodeInduction.Root.sym from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Q5Bounds.Frontend.CodeInduction.Root.conflict
  Q5Bounds.Frontend.CodeInduction.Root.nonzero from Q5Bounds.Q5.Lower.Frontend.CodeRootPairOrder
open Q5Bounds.Frontend.CodeInduction.Root (lessOfAdd sym conflict nonzero)

variable {F : Ctx} {Γ : Assumptions F}

abbrev nextName (i : Variable F Kind.num) := nu (succ (number i))

private def fiber (u : Variable F Kind.raw) (n : Num F) : Form (.num :: F) :=
  (Formula.equal (.fvar (.there u)) (name .here)).conj (numLess top (n.weakenFree Kind.num))

private theorem emptyOrder (i : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) zero) 4 1) :
    Deduction Γ .falsum 16 12 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) zero
  let Δ := p :: liftHyps .num Γ
  have a := Calibrate.strip (Γ:=Δ) (.there i) top zero .here
  exact Deduction.exE (b:=p) (q:=.falsum) h (conflict rfl a (nonzero _))

theorem empty (u : Variable F Kind.raw) (N : Ref Γ (numeralLaw F))
    (e : Ref Γ (member (.fvar u) (nu zero))) : Deduction Γ .falsum 16 16 := by
  have law : Deduction Γ ((member (.fvar u) (nu zero)).iff (numeralMembers (.fvar u) zero)) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound zero
  let b := fiber u zero
  have h : Deduction (b :: liftHyps .num Γ) b 0 0 := .hyp .here
  have lt : Deduction (b :: liftHyps .num Γ) (numLess (number .here) zero) 4 1 :=
    h.right.enlarge (by change 2 ≤ 4; decide) le_rfl
  exact Deduction.exE (b:=b) (q:=.falsum) (Calibrate.forward law e rfl rfl) (emptyOrder _ lt)

private theorem increase (i j : Variable F Kind.num)
    (h : Deduction Γ (numLess (number i) (number j)) 4 1) :
    Deduction Γ (numLess (number i) (succ (number j))) 16 10 := by
  let p : Form (.num :: F) := .equal (plus (number (.there i)) (succ top)) (number (.there j))
  let Δ := p :: liftHyps .num Γ
  have a : Deduction Δ p 16 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  exact Deduction.exE (b:=p) (q:=numLess (number i) (succ (number j))) h
    (lessOfAdd (succ top) a)

private theorem witness (u : Variable F Kind.raw) (m i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (e : Deduction Γ (.equal (.fvar u) (name m)) 4 1)
    (lt : Deduction Γ (numLess (number m) (succ (number i))) 16 10) :
    Deduction Γ (member (.fvar u) (nextName i)) 16 13 := by
  have law : Deduction Γ ((member (.fvar u) (nextName i)).iff
      (numeralMembers (.fvar u) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (succ (number i))
  have hit : Deduction Γ (numeralMembers (.fvar u) (succ (number i))) 16 12 :=
    Deduction.exIBound (k:=16) _ (number m) (e.andI lt)
  exact law.backward.mp hit

theorem last (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F)) :
    Deduction Γ (member (name i) (nextName i)) 16 13 := by
  have law : Deduction Γ ((member (name i) (nextName i)).iff
      (numeralMembers (name i) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (succ (number i))
  have eq : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have hit : Deduction Γ (numeralMembers (name i) (succ (number i))) 8 10 :=
    Deduction.exIBound (k:=8) _ (number i) (eq.andI (Root.ltSucc (number i)))
  exact (law.backward.mp hit).enlarge (by change 8 ≤ 16; decide) (by decide)

theorem includeOld (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (h : Ref Γ (member (.fvar u) (name i))) :
    Deduction Γ (member (.fvar u) (nextName i)) 16 17 := by
  have law : Deduction Γ ((member (.fvar u) (name i)).iff
      (numeralMembers (.fvar u) (number i))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (number i)
  let b := fiber u (number i)
  let Δ := b :: liftHyps .num Γ
  have f : Deduction Δ b 0 0 := .hyp .here
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .num N)
  have lo := increase (Γ:=Δ) .here (.there i) (f.right.enlarge (by change 2 ≤ 4; decide) le_rfl)
  have v := witness (.there u) .here (.there i) n (f.left.enlarge (by change 2 ≤ 4; decide) le_rfl) lo
  exact Deduction.exE (b:=b) (q:=member (.fvar u) (nextName i)) (Calibrate.forward law h rfl rfl) v

def alternatives (u : Variable F Kind.raw) (i : Variable F Kind.num) :=
  (member (.fvar u) (name i)).disj (.equal (.fvar u) (name i))

private theorem casesOf (u : Variable F Kind.raw) (m i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (eq : Deduction Γ (.equal (.fvar u) (name m)) 4 1)
    (comp : Deduction Γ (Numeric.upTo m i) 16 (Γ.length+40)) :
    Deduction Γ (alternatives u i) 16 (Γ.length+50) := by
  let p := numLess (number m) (number i)
  let q := Formula.equal (number i) (number m)
  have law : Deduction Γ ((member (.fvar u) (name i)).iff
      (numeralMembers (.fvar u) (number i))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (number i)
  have hit : Deduction (p :: Γ) (numeralMembers (.fvar u) (number i)) 4 5 :=
    Deduction.exIBound (k:=4) _ (number m) ((eq.weaken p).andI (.hyp .here))
  have edge := (law.backward.weaken p).mp hit
  have rev := sym (show Deduction (q :: Γ) q 16 0 from
    (Deduction.hyp .here).enlarge (by decide) le_rfl)
  have same : Deduction (q :: Γ) (.equal (.fvar u) (name i)) 16 4 :=
    rev.eqSubstBound (.equal (.fvar u) (nu (.bvar .here))) (eq.weaken q)
  obtain ⟨a,ar,ah⟩ := edge
  obtain ⟨b,br,bh⟩ := same
  obtain ⟨t,tr,th⟩ := comp
  refine ⟨t.orE a.orL b.orR,?_,?_⟩
  · simp only [orE,orL,orR,Proof.rank]
    change max t.rank (max (max (max b.rank 2) 2) (max (max (max a.rank 2) 2) 6)) ≤ 16
    change a.rank ≤ 7 at ar
    omega
  · change max t.height (max (max b.height 0 + 1 + 1) (max (max a.height 0 + 1 + 1) 0 + 1) + 1) + 1 ≤ _
    omega

theorem split (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (h : Ref Γ (member (.fvar u) (nextName i))) :
    Deduction Γ (alternatives u i) 16 (Γ.length+55) := by
  have law : Deduction Γ ((member (.fvar u) (nextName i)).iff
      (numeralMembers (.fvar u) (succ (number i)))) 7 2 :=
    ((Deduction.hyp N).allEBound (.fvar u)).allEBound (succ (number i))
  let b := fiber u (succ (number i))
  let Δ := b :: liftHyps .num Γ
  have f : Deduction Δ b 0 0 := .hyp .here
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .num N)
  have lo := Calibrate.upTo (Γ:=Δ) .here (.there i)
    (f.right.enlarge (by change 2 ≤ 4; decide) le_rfl)
  have v := casesOf (.there u) .here (.there i) n (f.left.enlarge (by change 2 ≤ 4; decide) le_rfl) lo
  apply (Deduction.exE (b:=b) (q:=alternatives u i) (Calibrate.forward law h rfl rfl) v).enlarge
  · change 16 ≤ 16; decide
  · simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Literal
end
