import Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge

/-! # Literal membership yields quotient membership for arbitrary terms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Link.Accept
open private Link.Accept.Rep.representative Link.Accept.Rep.expose Link.Accept.Rep.repRank
  Link.Accept.Rep.fill_eq from Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge
open private Line.drop from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem pairsStart :
    Deduction start (.fromSentence RawRelationCodes.unorderedPairs) 5961 126 := by
  have p := Local.Vacant.inSetup Quot.Input.pairsAtContext
  exact p.enlarge le_rfl (by decide)

private theorem selfMember (w : Raw F)
    (u : Variable F Kind.raw) (h : Deduction Γ (member (.fvar u) w) 0 0)
    (a : Deduction Γ (nameEquality (.fvar u) (.fvar u)) 16000 14001) :
    Deduction Γ (quotientMember (.fvar u) w) 16000 14004 := by
  have b : Deduction Γ ((member (.fvar u) w).conj (nameEquality (.fvar u) (.fvar u)))
      16000 14003 := by
    apply (h.andI a).enlarge _ (by decide)
    have m : formulaRank (member (.fvar u) w) = 0 := rfl
    have e := Rep.erank (.fvar u) (.fvar u)
    simp only [formulaRank,m]; omega
  have r : (Link.Accept.Rep.representative u w).instantiateFreeTop (.fvar u) =
      (member (.fvar u) w).conj (nameEquality (.fvar u) (.fvar u)) := by
    change (member (.fvar u) ((w.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop (.fvar u)))).conj _ = _
    rw [Line.drop]
    exact congrArg (Formula.conj _) (subst_nameEquality (.fvar (.there u)) top
      (VariableSubstitution.instantiateFreeTop (.fvar u)))
  rw [← r] at b
  rw [Link.Accept.Rep.expose]
  obtain ⟨t,tr,th⟩ := b
  refine ⟨Proof.exI _ (.fvar u) t,?_,?_⟩
  · rw [rank_exI]
    have e := Link.Accept.Rep.repRank u w
    simp only [sortRank]; omega
  · rw [height_exI]; omega

theorem quotient {x w : Raw F}
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 148)
    (small : F.length ≤ 96) (short : Γ.length ≤ 96)
    (h : Deduction Γ (member x w) k d) :
    Deduction Γ (quotientMember x w) (max k 16000) (max d 16000 + 20) := by
  let t := w.weakenFree Kind.raw
  have a : Deduction (liftHyps .raw Γ) (nameEquality top top) 16000 14000 := by
    rw [Link.Accept.Rep.fill_eq]
    apply Quot.Diagonal.reflexive .here _ _ (Quot.Compose.liftPairs .raw p)
    · simp only [List.length_cons]; omega
    · simp only [liftHyps,List.length_map]; omega
  have step := selfMember (Γ:=member top t :: liftHyps .raw Γ) t .here (.hyp .here)
    (a.weaken _)
  have b := step.intro.allI.allE x
  have r : ((member top t).imp (quotientMember top t)).instantiateFreeTop x =
      (member x w).imp (quotientMember x w) := by
    change (member x (t.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop x))).imp (inst (quotientMember top t)
      (VariableSubstitution.instantiateFreeTop x)) = _
    rw [subst_quotientMember]
    unfold t
    rw [Line.drop]
    rfl
  rw [r] at b
  refine (b.mp h).enlarge ?_ (by omega)
  have m : formulaRank (member top t) = 0 := rfl
  have e := Rep.qrank (.fvar .here) t
  simp only [formulaRank,m]
  omega

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
