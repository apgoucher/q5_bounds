import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase

/-! # Opening the quotient membership witness

The equality test is handled as a single binary pattern when
changing the bound variable of the membership formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Rep
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F}

private def representative (u : Variable F Kind.raw) (x : Raw F) : Form (.raw :: F) :=
  (member top (x.weakenFree Kind.raw)).conj (nameEquality (.fvar (.there u)) top)

open private Q5Bounds.Frontend.abstractTerm from Q5Bounds.Q5.Lower.Frontend.Reflect
open private Line.drop from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open RawBisimulation (Pattern binary equalityPattern)
open RawEventualHeredity (relation)
open private LaverWA0.RawEventualHeredity.eqOpen from Q5Bounds.Compiler.Terminal

private def test (u : Variable F Kind.raw) (x : Raw F) (E : Pattern) : Desc F :=
  (binary (B := [.raw,.raw,.raw]) E (.bvar (.there .here)) (.bvar .here)).substitute
    (.map (VariableSubstitution.liftBound Kind.raw
      (VariableSubstitution.cons (.fvar u) (VariableSubstitution.cons x VariableSubstitution.empty)))
      (VariableSubstitution.weakenBound (σ := language) Kind.raw VariableSubstitution.empty))

private def fill (E : Pattern) (x y : Raw F) :=
  E.substitute (.map (VariableSubstitution.cons x
    (VariableSubstitution.cons y VariableSubstitution.empty)) VariableSubstitution.empty)

private theorem fill_eq (x y : Raw F) :
    nameEquality x y = fill (equalityPattern relation) x y := by
  simp only [nameEquality,inst,LaverWA0.RawEventualHeredity.eqOpen,
    Formula.substituteFree,Substitution.free_map,fill,Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private theorem closeTest (u : Variable F Kind.raw) (x : Raw F) (E : Pattern) :
    test u x E = (fill E (.fvar (.there u)) top).abstractFreeTop := by
  simp only [test,binary,fill,Formula.abstractFreeTop,Substitution.abstractFreeTop,
    Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private def boundMember (x : Raw F) : Desc F :=
  .rel .member (.cons (.bvar .here) (.cons (x.weakenBound Kind.raw) .nil))

private def boundMemberAux (y : Raw (.raw :: F)) : Desc F :=
  .rel .member (.cons (.bvar .here) (.cons (y.substituteMapped
    (VariableSubstitution.abstractBound (σ := language) Kind.raw)
    VariableSubstitution.abstractFreeTop) .nil))

private theorem expose (u : Variable F Kind.raw) (x : Raw F) :
    quotientMember (.fvar u) x = (representative u x).existsFreeTop Kind.raw := by
  change Formula.existsE (σ:=language) Kind.raw ((boundMember x).conj (test u x (equalityPattern relation))) = _
  have m : boundMember x = (member top (x.weakenFree Kind.raw)).abstractFreeTop := by
    change boundMember x = boundMemberAux (x.weakenFree Kind.raw)
    simp only [boundMemberAux,boundMember,Q5Bounds.Frontend.abstractTerm]
  rw [representative,closeTest,← fill_eq,m]
  rfl

theorem qrank (x y : Raw F) : formulaRank (quotientMember x y) ≤ 18 := by
  have h := Line.read_rank (.mem 0 1) (SetArithmetic.two x y)
  rw [Line.read_ambient] at h
  exact h

theorem erank (x y : Raw F) : formulaRank (nameEquality x y) ≤ 18 := by
  have h := Line.read_rank (.eq 0 1) (SetArithmetic.two x y)
  rw [Line.read_ambient] at h
  exact h

private theorem repRank (u : Variable F Kind.raw) (x : Raw F) :
    formulaRank (representative u x) ≤ 18 := by
  have h := qrank (.fvar u) x
  rw [expose,formulaRank_ex] at h
  omega

theorem put (u : Variable F Kind.raw) (x z : Raw F)
    (h : Deduction Γ (member z x) 128 32)
    (a : Deduction Γ (nameEquality (.fvar u) z) 128 32) :
    Deduction Γ (quotientMember (.fvar u) x) 128 35 := by
  have hq : Deduction Γ ((member z x).conj (nameEquality (.fvar u) z)) 128 34 := by
    apply (h.andI a).enlarge _ le_rfl
    have m : formulaRank (member z x) = 0 := rfl
    have e := erank (.fvar u) z
    simp only [formulaRank,m]; omega
  have r : (representative u x).instantiateFreeTop z =
      (member z x).conj (nameEquality (.fvar u) z) := by
    change (member z ((x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop z))).conj _ = _
    rw [Line.drop]
    exact congrArg (Formula.conj (member z x)) (subst_nameEquality (.fvar (.there u)) top
      (VariableSubstitution.instantiateFreeTop z))
  rw [← r] at hq
  rw [expose]
  obtain ⟨t,tr,th⟩ := hq
  refine ⟨Proof.exI _ z t,?_,?_⟩
  · rw [rank_exI]
    have e := repRank u x
    simp only [sortRank]; omega
  · rw [height_exI]; omega

theorem transport (u z : Variable F Kind.raw) (i : Variable F Kind.num)
    (e : Ref Γ (.equal (.fvar z) (name i))) (h : Ref Γ (nameEquality (.fvar u) (.fvar z))) :
    Deduction Γ (nameEquality (.fvar u) (name i)) 128 35 := by
  let p : Form (.raw :: F) := nameEquality (.fvar (.there u)) top
  have atZ : p.instantiateFreeTop (.fvar z) = nameEquality (.fvar u) (.fvar z) :=
    subst_nameEquality (.fvar (.there u)) top (VariableSubstitution.instantiateFreeTop (.fvar z))
  have atI : p.instantiateFreeTop (name i) = nameEquality (.fvar u) (name i) :=
    subst_nameEquality (.fvar (.there u)) top (VariableSubstitution.instantiateFreeTop (name i))
  rw [← atI]
  have a : Deduction Γ (p.instantiateFreeTop (.fvar z)) 0 0 := by rw [atZ]; exact .hyp h
  obtain ⟨b,br,bh⟩ := a
  let eq : Proof Γ (.equal (.fvar z) (name i)) := .hyp e
  refine ⟨eq.eqSubst p b,?_,?_⟩
  · rw [rank_eqSubst]
    have r : formulaRank p ≤ 18 := erank _ _
    have q : eq.rank = 0 := rfl
    omega
  · rw [height_eqSubst]
    have q : eq.height = 0 := rfl
    omega

def inside (Γ : Assumptions F) (u : Variable F Kind.raw) (x : Raw F) :=
  member top (x.weakenFree Kind.raw) :: nameEquality (.fvar (.there u)) top ::
    representative u x :: liftHyps .raw Γ

theorem under (u : Variable F Kind.raw) (x : Raw F) {q : Form F}
    (h : Ref Γ (quotientMember (.fvar u) x)) (r : formulaRank q ≤ 64)
    (d : Deduction (inside Γ u x) (q.weakenFree Kind.raw) 256 512) :
    Deduction Γ q 256 528 := by
  let Δ := representative u x :: liftHyps .raw Γ
  have a : Deduction Δ (representative u x) 0 0 := .hyp .here
  have c := a.right.cut ((a.left.weaken _).cut d)
  have b : Deduction Δ (q.weakenFree Kind.raw) 256 520 := by
    apply c.enlarge
    · have e := erank (.fvar (.there u)) (top : Raw (.raw :: F))
      simp only [formulaRank,member,formulaRank_weaken]; omega
    · decide
  have v := Deduction.hyp h
  rw [expose] at v
  apply (Deduction.exE (b:=representative u x) (q:=q) v b).enlarge
  · have a := repRank u x; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept.Rep
end
