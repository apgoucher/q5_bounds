import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalLiteral

/-! # Successor and zero in the ambient set language

Keep the representative of a quotient member fixed while testing
the literal numeral law. In the new-member branch its literal equality
with the preceding numeral transports the existing bisimulation.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawAccessibleNames (guard)
open Literal (nextName)
open Rep (qrank erank put transport inside under)
open Proof
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen

variable {F : Ctx} {Γ : Assumptions F}

private def choice (u : Variable F Kind.raw) (i : Variable F Kind.num) : Form F :=
  ((quotientMember (.fvar u) (name i)).imp .falsum).imp (nameEquality (.fvar u) (name i))

private theorem shiftChoice (u : Variable F Kind.raw) (i : Variable F Kind.num) :
    (choice u i).weakenFree Kind.raw = choice (.there u) (.there i) := by
  change (((quotientMember (.fvar u) (name i)).weakenFree Kind.raw).imp .falsum).imp
    ((nameEquality (.fvar u) (name i)).weakenFree Kind.raw) = _
  rw [Line.Gen.wk,Line.Gen.wk,subst_quotientMember,subst_nameEquality]
  rfl

private theorem choiceRank (u : Variable F Kind.raw) (i : Variable F Kind.num) :
    formulaRank (choice u i) ≤ 64 := by
  have a := erank (.fvar u) (name i)
  have b := qrank (.fvar u) (name i)
  simp only [choice,formulaRank]; omega

private theorem alternative (u z : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (m : Ref Γ (member (.fvar z) (nextName i)))
    (eq : Ref Γ (nameEquality (.fvar u) (.fvar z))) (small : Γ.length ≤ 128) :
    Deduction Γ (choice u i) 256 512 := by
  let p := member (.fvar z) (name i)
  let q := Formula.equal (.fvar z) (name i)
  let a := quotientMember (.fvar u) (name i)
  let b := nameEquality (.fvar u) (name i)
  have ha : Deduction (p :: Γ) a 128 35 :=
    put u (name i) (.fvar z) ((Deduction.hyp .here).enlarge (by decide) (by decide))
      ((Deduction.hyp (.there eq)).enlarge (by decide) (by decide))
  have hb : Deduction (q :: Γ) b 128 35 := transport u z i .here (.there eq)
  have ar : formulaRank a ≤ 18 := qrank _ _
  have br : formulaRank b ≤ 18 := erank _ _
  have ra : formulaRank p = 0 := rfl
  have rb : formulaRank q = 0 := rfl
  obtain ⟨f,fr,fh⟩ := ha
  obtain ⟨g,gr,gh⟩ := hb
  have h : Deduction Γ (p.disj q) 16 (Γ.length+55) := Literal.split z i N m
  obtain ⟨t,tr,th⟩ := h
  change Deduction Γ ((a.imp .falsum).imp b) _ _
  refine ⟨t.orE (.intro (Proof.falseE ((Proof.hyp .here).mp (f.weaken _))))
    (.intro (g.weaken _)),?_,?_⟩
  · simp only [orE,Proof.falseE,Proof.rank,formulaRank,ra,rb]; omega
  · simp only [orE,Proof.falseE,height]; omega

private theorem outgoing (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (small : Γ.length ≤ 120) :
    Deduction Γ ((quotientMember (.fvar u) (nextName i)).imp (choice u i)) 256 529 := by
  let p := quotientMember (.fvar u) (nextName i)
  have h : Deduction (p :: Γ) (choice u i) 256 528 := by
    apply under u (nextName i) .here (choiceRank u i)
    let Δ := inside (p :: Γ) u (nextName i)
    have n : Ref Δ (numeralLaw _) :=
      .there (.there (.there (Numeric.shift .raw (.there N))))
    have len : Δ.length ≤ 128 := by
      simp only [Δ,inside,liftHyps,List.length_map,List.length_cons]; omega
    rw [shiftChoice]
    exact alternative (.there u) .here (.there i) n .here (.there .here) len
  apply h.intro.enlarge _ le_rfl
  have a : formulaRank p ≤ 18 := qrank _ _
  have b := choiceRank u i
  rw [formulaRank]; omega

private theorem monotone (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (m : Ref Γ (quotientMember (.fvar u) (name i))) :
    Deduction Γ (quotientMember (.fvar u) (nextName i)) 256 528 := by
  apply under u (name i) m ((qrank _ _).trans (by decide))
  let Δ := inside Γ u (name i)
  have n : Ref Δ (numeralLaw _) := .there (.there (.there (Numeric.shift .raw N)))
  have a := Literal.includeOld .here (.there i) n .here
  have b : Deduction Δ (nameEquality (.fvar (.there u)) top) 0 0 := .hyp (.there .here)
  rw [Line.Gen.wk,subst_quotientMember]
  exact (put (.there u) (nextName (.there i)) top (a.enlarge (by decide) (by decide))
    (b.enlarge (by decide) (by decide))).enlarge (by decide) (by decide)

private theorem combine {a b c : Form F} (ar : formulaRank a ≤ 18)
    (br : formulaRank b ≤ 18) (cr : formulaRank c ≤ 18)
    (l : Deduction (a :: Γ) c 256 528) (r : Deduction (b :: Γ) c 128 35) :
    Deduction Γ (((a.imp .falsum).imp b).imp c) 256 550 := by
  obtain ⟨f,fr,fh⟩ := l
  obtain ⟨g,gr,gh⟩ := r
  let p := (a.imp .falsum).imp b
  let x : Proof (a :: p :: Γ) c := ((f.intro.weaken p).weaken _).mp (.hyp .here)
  let y : Proof (a.neg :: p :: Γ) (a.imp .falsum) :=
    .intro (.contradiction (.hyp .here) (.hyp (.there .here)))
  let z : Proof (a.neg :: p :: Γ) c :=
    ((g.intro.weaken p).weaken _).mp ((Proof.hyp (.there .here)).mp y)
  refine ⟨.intro (Proof.byCases a x z),?_,?_⟩
  · have dist (i j k : Nat) : max i j + k = max (i+k) (j+k) := by omega
    simp only [x,y,z,p,Proof.byCases,Proof.rank,rank_contradiction,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [x,y,z,Proof.byCases,height,height_contradiction]; omega

private theorem incoming (u : Variable F Kind.raw) (i : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) :
    Deduction Γ ((choice u i).imp (quotientMember (.fvar u) (nextName i))) 256 550 := by
  have a := qrank (.fvar u) (name i)
  have b := erank (.fvar u) (name i)
  apply combine a b (qrank _ _)
  · exact monotone u i (.there N) .here
  · exact put u (nextName i) (name i) ((Literal.last i (.there N)).enlarge (by decide) (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide))

private theorem iffIntro {a b : Form F} (ar : formulaRank a ≤ 18) (br : formulaRank b ≤ 64)
    (l : Deduction Γ (a.imp b) 256 529) (r : Deduction Γ (b.imp a) 256 550) :
    Deduction Γ (both (a.imp b) (b.imp a)) 256 560 := by
  let p := (a.imp b).imp ((b.imp a).imp .falsum)
  have f : Deduction (p :: Γ) p 0 0 := .hyp .here
  apply ((f.mp (l.weaken _)).mp (r.weaken _)).intro.enlarge
  · simp only [p,formulaRank]; omega
  · decide

theorem successorNumeral (i : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (small : Γ.length ≤ 100) :
    Deduction Γ (Line.read (VonNeumannArithmetic.successor 0 1)
      (SetArithmetic.two (name i) (nu (Root.succ (number i))))) 8192 8192 := by
  rw [Line.read_ambient]
  let Δ := guard top :: liftHyps .raw Γ
  let a := quotientMember top (nextName (F:=.raw::F) (.there i))
  let b := choice (F:=.raw::F) .here (.there i)
  have n : Ref Δ (numeralLaw _) := .there (Numeric.shift .raw N)
  have len : Δ.length ≤ 120 := by
    simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega
  have ar : formulaRank a ≤ 18 := qrank _ _
  have br : formulaRank b ≤ 64 := choiceRank _ _
  have h := iffIntro ar br (outgoing .here (.there i) n len) (incoming .here (.there i) n)
  change Deduction Γ (((guard top).imp (both (a.imp b) (b.imp a))).forallFreeTop Kind.raw) _ _
  apply h.intro.allI.enlarge
  · have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
    simp only [both,formulaRank,g]; omega
  · decide

theorem emptyNumeral (N : Ref Γ (numeralLaw F)) (_small : Γ.length ≤ 100) :
    Deduction Γ (Line.read (VonNeumannArithmetic.empty 0)
      (fun _ : Fin 1 => nu Root.zero)) 8192 8192 := by
  rw [Line.read_ambient]
  let p := quotientMember (top : Raw (.raw :: F)) (nu Root.zero)
  let Δ := p :: guard top :: liftHyps .raw Γ
  have n : Ref Δ (numeralLaw _) := .there (.there (Numeric.shift .raw N))
  have h : Deduction Δ .falsum 256 528 := by
    apply under .here (nu Root.zero) .here (by change 0 ≤ 64; decide)
    let Θ := inside Δ .here (nu Root.zero)
    have w : Ref Θ (numeralLaw _) := .there (.there (.there (Numeric.shift .raw n)))
    exact (Literal.empty .here w .here).enlarge (by decide) (by decide)
  change Deduction Γ (((guard top).imp (p.imp .falsum)).forallFreeTop Kind.raw) _ _
  apply h.intro.intro.allI.enlarge
  · have r : formulaRank p ≤ 18 := qrank _ _
    have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
    simp only [formulaRank,g]; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
