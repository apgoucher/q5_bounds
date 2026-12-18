import Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryPair
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc

/-! # Membership in an accessible pair

A representative in the raw pair is literally one of its two entries.
Substituting that equality into the representative's bisimulation proof
gives the set-language disjunction. In the reverse direction either
entry supplies the required representative. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Pairing
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link (both)
open ForcedFinish.Link.Accept.Rep (erank qrank put inside under)
open Proof
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private ForcedFinish.Link.Accept.combine ForcedFinish.Link.Accept.iffIntro
  from Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc
variable {F : Ctx} {Γ : Assumptions F} {x y z u t : Id F}

abbrev choice (u x y : Id F) := ((same u x).imp .falsum).imp (same u y)

theorem choiceRank (u x y : Id F) : formulaRank (choice u x y) ≤ 64 := by
  have a : formulaRank (same u x) ≤ 18 := erank _ _
  have b : formulaRank (same u y) ≤ 18 := erank _ _
  simp only [formulaRank]; omega

private theorem shift (u x y : Id F) :
    (choice u x y).weakenFree Kind.raw = choice (up u) (up x) (up y) := by
  change (((same u x).weakenFree Kind.raw).imp .falsum).imp
    ((same u y).weakenFree Kind.raw) = _
  unfold same
  rw [Line.Gen.wk,Line.Gen.wk,subst_nameEquality,subst_nameEquality]
  rfl

private theorem transport (e : Ref Γ (equal t x)) (h : Ref Γ (same u t)) :
    Deduction Γ (same u x) 128 35 := by
  let p : Form (.raw :: F) := same (up u) .here
  have atVar (i : Id F) : p.instantiateFreeTop (obj i) = same u i :=
    subst_nameEquality (obj (up u)) top (VariableSubstitution.instantiateFreeTop (obj i))
  have a : Deduction Γ (p.instantiateFreeTop (obj t)) 0 0 := by rw [atVar]; exact .hyp h
  obtain ⟨w,wr,wh⟩ := a
  rw [← atVar x]
  refine ⟨(Proof.hyp e).eqSubst p w,?_,?_⟩
  · have r : formulaRank p ≤ 18 := erank _ _
    rw [rank_eqSubst,Proof.rank]
    omega
  · rw [height_eqSubst,height]
    omega

private theorem alternative (i : Ref Γ (data x y z)) (m : Ref Γ (literal t z))
    (e : Ref Γ (same u t)) : Deduction Γ (choice u x y) 256 512 := by
  have a : formulaRank (same u x) ≤ 18 := erank _ _
  have b : formulaRank (same u y) ≤ 18 := erank _ _
  obtain ⟨l,lr,lh⟩ := transport (x:=x) .here (.there e)
  obtain ⟨r,rr,rh⟩ := transport (x:=y) .here (.there e)
  obtain ⟨w,wr,wh⟩ := split i m
  unfold choice
  refine ⟨w.orE (.intro (Proof.falseE ((Proof.hyp .here).mp (l.weaken _))))
    (.intro (r.weaken _)),?_,?_⟩
  · simp only [orE,Proof.falseE,Proof.rank,formulaRank,equal]; omega
  · simp only [orE,Proof.falseE,height]; omega

private theorem outgoing (u : Id F) (i : Ref Γ (data x y z)) :
    Deduction Γ ((belongsTo u z).imp (choice u x y)) 256 529 := by
  have a : Deduction (belongsTo u z :: Γ) (choice u x y) 256 528 := by
    apply under u (obj z) .here (choiceRank u x y)
    obtain ⟨j⟩ := raisePair (.there (q:=belongsTo u z) i)
    rw [shift]
    exact alternative (.there (.there (.there j))) .here (.there .here)
  apply a.intro.enlarge _ le_rfl
  have p : formulaRank (belongsTo u z) ≤ 18 := qrank _ _
  have q := choiceRank u x y
  rw [formulaRank]; omega

private theorem incoming (u : Id F) (i : Ref Γ (data x y z)) :
    Deduction Γ ((choice u x y).imp (belongsTo u z)) 256 550 := by
  apply ForcedFinish.Link.Accept.combine (erank _ _) (erank _ _) (qrank _ _)
  · exact (put u (obj z) (obj x) ((left i).weaken _ |>.enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))).enlarge (by decide) (by decide)
  · exact put u (obj z) (obj y) ((right i).weaken _ |>.enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))

def description (x y z : Id F) : Form F :=
  let p := belongsTo .here (up z)
  let q := choice .here (up x) (up y)
  ((guard top).imp (both (p.imp q) (q.imp p))).forallFreeTop Kind.raw

theorem describe (i : Ref Γ (data x y z)) :
    Deduction Γ (description x y z) 256 562 := by
  obtain ⟨j⟩ := raisePair i
  let p := belongsTo .here (up z)
  let q := choice .here (up x) (up y)
  have a : formulaRank p ≤ 18 := qrank _ _
  have b : formulaRank q ≤ 64 := choiceRank _ _ _
  have h := ForcedFinish.Link.Accept.iffIntro a b (outgoing .here (.there (q:=guard top) j))
    (incoming .here (.there j))
  apply h.intro.allI.enlarge _ le_rfl
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  simp only [both,formulaRank,g]; omega

end Q5Bounds.Frontend.SetProof.Pairing
end
