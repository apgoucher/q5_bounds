import Q5Bounds.Q5.Lower.Frontend.CodePositiveCover

/-! # Literal numeral members cover the quotient members -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish.Link.Accept
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
open private renameRep from Q5Bounds.Q5.Lower.Frontend.CodePositiveCover

variable {F : Ctx} {Γ : Assumptions F}

def literal (u : Variable F Kind.raw) : Form (.num :: F) :=
  (guard (name .here)).conj (.equal (.fvar (.there u)) (name .here))

def namesOnly (w : Raw F) : Form F :=
  ((member top (old w)).imp ((literal .here).existsFreeTop Kind.num)).forallFreeTop Kind.raw

theorem namesRank (w : Raw F) : formulaRank (namesOnly w) ≤ 32 := by
  simp only [namesOnly,formulaRank_all,formulaRank,member,formulaRank_ex,literal,rank_guard]
  decide

theorem repRank (u : Variable F Kind.raw) : formulaRank (represents u) ≤ 18 := by
  rw [represents,formulaRank_ex]
  exact max_le (by decide) (tokenRank _)

private theorem liftEq (u v : Variable F Kind.raw) :
    (nameEquality (.fvar u) (.fvar v)).weakenFree Kind.num =
      nameEquality (.fvar (.there u)) (.fvar (.there v)) := by
  rw [Line.Gen.wk,subst_nameEquality]
  rfl

/-- A literal equality suffices to replace the representative in the
quotient equality, while retaining the guard on the same numeral. -/
private theorem asToken (u v : Variable F Kind.raw)
    (e : Ref Γ (nameEquality (.fvar u) (.fvar v))) :
    Deduction (literal v :: liftHyps .num Γ) (token u) 256 40 := by
  let Δ := literal v :: liftHyps .num Γ
  let eq : Form (.num :: F) := .equal (.fvar (.there v)) (name .here)
  have m := Numeric.shift .num e
  rw [liftEq] at m
  have t : Deduction (eq :: Δ) (nameEquality (.fvar (.there u)) (name .here)) 128 35 :=
    Rep.transport (.there u) (.there v) .here .here (.there (.there m))
  have a : Deduction Δ (literal v) 0 0 := .hyp .here
  have r := Rep.erank (.fvar (.there u)) (name (F:=.num :: F) .here)
  apply (a.left.andI (a.right.cut t)).enlarge
  · simp only [formulaRank,rank_guard]; omega
  · omega

private theorem fromLiteral (u v : Variable F Kind.raw)
    (e : Ref Γ (nameEquality (.fvar u) (.fvar v)))
    (a : Deduction Γ ((literal v).existsFreeTop Kind.num) 256 2) :
    Deduction Γ (represents u) 256 48 := by
  obtain ⟨t,r,d⟩ := asToken u v e
  have body : Deduction (literal v :: liftHyps .num Γ)
      ((represents u).weakenFree Kind.num) 256 41 := by
    refine ⟨t.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      exact max_le r ((Nat.add_le_add_right (max_le (by decide : sortRank Kind.num ≤ 18) (tokenRank u)) 2).trans (by decide))
    · erw [height_exIHere]; exact Nat.succ_le_succ d
  apply (Deduction.exE (b:=literal v) (q:=represents u) a body).enlarge
  · have h := repRank u
    simp only [literal,formulaRank,rank_guard]
    omega
  · decide

theorem memberRep (u : Variable F Kind.raw) (w : Raw F)
    (law : Ref Γ (namesOnly w)) (m : Ref Γ (quotientMember (.fvar u) w)) :
    Deduction Γ (represents u) 256 528 := by
  apply Rep.under u w m ((repRank _).trans (by decide))
  let Δ := Rep.inside Γ u w
  let p : Form (.raw :: F) := (member top (old w)).imp ((literal .here).existsFreeTop Kind.num)
  let q : Proof Δ ((p.forallFreeTop Kind.raw : Form F).weakenFree Kind.raw) :=
    .hyp (.there (.there (.there (Numeric.shift .raw law))))
  have b : Deduction Δ p 256 1 := by
    refine ⟨q.allEHere,?_,?_⟩
    · erw [rank_allEHere]
      have h := namesRank w
      change formulaRank (p.forallFreeTop Kind.raw) ≤ 32 at h
      rw [formulaRank_all] at h
      have r : q.rank = 0 := rfl
      exact max_le (r.le.trans (by decide)) (by omega)
    · erw [height_allEHere]; exact le_rfl
  rw [show (represents u).weakenFree Kind.raw = represents (.there u)
    from renameRep (VariableRenaming.weaken Kind.raw) u]
  have a := (b.mp (.hyp .here)).enlarge (show max 0 256 ≤ 256 by decide) le_rfl
  exact (fromLiteral (.there u) .here (.there .here) a).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Positive
end
