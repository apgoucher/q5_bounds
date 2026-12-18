import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural

/-! # Literal members of the owner of the guarded numerals -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

private theorem memberVar (i : Variable F Kind.num) (w : Variable F Kind.raw)
    (m : Deduction Γ (members (.fvar w)) 0 2)
    (g : Deduction Γ (guard (name i)) 0 0) :
    Deduction Γ (member (name i) (.fvar w)) 128 20 := by
  let p := (guard (name (F:=.num :: F) .here)).conj
    (Formula.equal (name (.there i)) (name .here))
  have e : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have v : Deduction Γ (p.existsFreeTop Kind.num) 64 6 := by
    have t := g.andI e
    apply (Deduction.exIBound p.abstractFreeTop (number i) t).enlarge
    · simp only [p,formulaRank_abstract,formulaRank,rank_guard]
      decide
    · decide
  have law : Deduction Γ ((member (name i) (.fvar w)).iff (p.existsFreeTop Kind.num)) 64 3 := by
    unfold members at m
    apply (m.allE (name i)).enlarge
    · simp only [member,literal,formulaRank,formulaRank_ex,rank_guard]
      decide
    · exact le_rfl
  apply (law.backward.mp v).enlarge
  · simp only [member,p,formulaRank,formulaRank_ex,rank_guard]
    decide
  · decide

/-- A guarded numeral is one of the owner's literal members. -/
theorem memberOfName (n : Root.Num F) (w : Variable F Kind.raw)
    (m : Ref Γ (members (.fvar w))) (g : Deduction Γ (guard (nu n)) 512 512) :
    Deduction Γ (member (nu n) (.fvar w)) 1024 520 := by
  let p := guard (name (F:=.num :: F) .here)
  have h := (Deduction.hyp m).lift .num
  rw [show (members (.fvar w)).weakenFree Kind.num = members (.fvar (.there w))
    from renameMembers (VariableRenaming.weaken Kind.num) w] at h
  have t : Deduction (p :: liftHyps .num Γ) (member (name .here) (.fvar (.there w))) 128 20 :=
    memberVar .here (.there w) (h.weaken p) (.hyp .here)
  have b := t.intro.allI.allE n
  have eq : p.instantiateFreeTop n = guard (nu n) :=
    subst_guard _ (VariableSubstitution.instantiateFreeTop n)
  change Deduction Γ ((p.instantiateFreeTop n).imp (member (nu n) (.fvar w))) _ _ at b
  rw [eq] at b
  apply (b.mp g).enlarge
  · simp only [p,member,formulaRank,rank_guard]
    decide
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
