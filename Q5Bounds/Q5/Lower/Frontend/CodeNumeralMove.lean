import Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveChoice

/-! # Replacing the predecessor in the numeral successor test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open ForcedFinish.Link (both)
open ForcedFinish.Link.Accept
open Quot.Move (alt altRank)
open RawAccessibleNames (guard)
open RawEventualStage (numeralLaw)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open SetArithmetic (two)
open Proof
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
open private Line.Gen.wk Line.Gen.wkTerm from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open Source.Forcing.Realize.Critical.Local.Owner (opened)
variable {F : Ctx} {Γ : Assumptions F}

private theorem changeRight {a b c : Form F} (ar : formulaRank a ≤ 18)
    (br : formulaRank b ≤ 64) (cr : formulaRank c ≤ 64)
    (h : Deduction Γ (both (a.imp b) (b.imp a)) 16000 8200)
    (t : Deduction Γ ((c.imp b).conj (b.imp c)) 16000 14161) :
    Deduction Γ (both (a.imp c) (c.imp a)) 16000 14180 := by
  obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get
    (by simp only [both,formulaRank]; omega) h
  have la := ((t.right.weaken a).mp ((l.weaken a).mp (.hyp .here))).intro
  have ra := ((r.weaken c).mp ((t.left.weaken c).mp (.hyp .here))).intro
  let q := (a.imp c).imp ((c.imp a).imp .falsum)
  have f : Deduction (q :: Γ) q 0 0 := .hyp .here
  apply ((f.mp (la.weaken q)).mp (ra.weaken q)).intro.enlarge
  · simp only [q,formulaRank]; omega
  · decide

private theorem quotientStep (x : Variable F Kind.raw) (y z : Raw F)
    (small : F.length ≤ 64) (short : Γ.length ≤ 64)
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 135)
    (e : Deduction Γ (nameEquality (.fvar x) y) 1024 16)
    (h : Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1) (two y z)) 8192 8192) :
    Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1) (two (.fvar x) z)) 16000 14182 := by
  let Δ := guard top :: liftHyps .raw Γ
  let a := quotientMember top (old z)
  let b := alt top (old y)
  let c := alt top (old (.fvar x))
  have ar : formulaRank a ≤ 18 := Rep.qrank _ _
  have br : formulaRank b ≤ 64 := altRank _ _
  have cr : formulaRank c ≤ 64 := altRank _ _
  have gr : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  rw [Line.read_ambient] at h ⊢
  change Deduction Γ (((guard top).imp (both (a.imp b) (b.imp a))).forallFreeTop Kind.raw) _ _ at h
  change Deduction Γ (((guard top).imp (both (a.imp c) (c.imp a))).forallFreeTop Kind.raw) _ _
  have i := Source.Forcing.Realize.Critical.Local.Owner.opened (D:=(guard top).imp (both (a.imp b) (b.imp a))) h
  have j : Deduction Δ (both (a.imp b) (b.imp a)) 16000 8200 := by
    apply ((i.weaken (guard top)).mp (.hyp .here)).enlarge
    · simp only [both,formulaRank,gr]; omega
    · decide
  have s := Quot.Move.atTerm (Γ:=Δ) .here (.there x) (old y)
    (((Quot.Merge.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
    (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega)
  have l := e.lift .raw
  have moved : (nameEquality (.fvar x) y).weakenFree Kind.raw =
      nameEquality (old (.fvar x)) (old y) := by
    rw [Line.Gen.wk,subst_nameEquality]
    exact congrArg₂ nameEquality (Line.Gen.wkTerm .raw (.fvar x)) (Line.Gen.wkTerm .raw y)
  rw [moved] at l
  have t : Deduction Δ ((c.imp b).conj (b.imp c)) 16000 14161 :=
    s.mp (l.weaken _)
  apply (changeRight ar br cr j t).intro.allI.enlarge _ le_rfl
  simp only [both,formulaRank,gr]; omega

theorem replaceNumeral (i : Variable F Kind.num) (x : Variable F Kind.raw)
    (small : F.length ≤ 64) (short : Γ.length ≤ 64)
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 135)
    (_N : Ref Γ (numeralLaw F)) (_g : Ref Γ (guard (name i))) (_gx : Ref Γ (guard (.fvar x)))
    (e : Deduction Γ (nameEquality (.fvar x) (name i)) 1024 16)
    (h : Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1)
      (two (name i) (nu (Root.succ (number i))))) 8192 8192) :
    Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1)
      (two (.fvar x) (nu (Root.succ (number i))))) (2^220) (2^220) :=
  (quotientStep x _ _ small short p e h).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
