import Q5Bounds.Q5.Lower.Frontend.CodeSetFinish
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge

/-! # Opening numerical representatives of the two positive witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open CodeInduction.ForcedFinish.Link.Accept.Rep (erank)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical
open Proof

variable {F G : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem renameExists (ρ : VariableRenaming F G) (p : Form (.num :: F)) :
    (p.existsFreeTop Kind.num).renameFree ρ =
      (p.renameFree (VariableRenaming.lift ρ)).existsFreeTop Kind.num := by
  change Formula.existsE Kind.num
    (p.abstractFreeTop.renameMapped (VariableRenaming.lift VariableRenaming.id) ρ) = _
  rw [VariableRenaming.lift_id]
  simp only [Formula.existsFreeTop,Formula.abstractFreeTop,Formula.renameFree,Renaming.free,
    Formula.rename,Substitution.abstractFreeTop,Formula.substitute]
  rw [← Formula.substituteMapped_of_renaming ρ,
    ← Formula.substituteMapped_of_renaming _ p,
    Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext _ i
  cases i <;> rfl

private theorem renameGuard (ρ : VariableRenaming F G) (i : Variable F Kind.num) :
    (guard (name i)).renameFree ρ = guard (name (ρ i)) := by
  rw [show (guard (name i)).renameFree ρ =
    inst (guard (name i)) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
  rfl

private theorem renameTest (ρ : VariableRenaming F G) (i : Variable F Kind.num) :
    (ReturnCheck.test i).renameFree (VariableRenaming.lift (VariableRenaming.lift ρ)) =
      ReturnCheck.test (ρ i) := by
  unfold ReturnCheck.test CodeReadout.plug
  simp only [Formula.renameFree,Renaming.free,Formula.rename]
  rw [← Formula.substituteMapped_of_renaming,Formula.substituteMapped_comp]
  congr 1
  · funext s j
    cases j with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there j => cases j with
        | here => rfl
        | there j => cases j
  · funext s j
    cases j

theorem liftGuarded (i : Variable F Kind.num) :
    (ReturnCheck.guarded i).weakenFree Kind.raw = ReturnCheck.guarded (.there i) := by
  let ρ : VariableRenaming F (Kind.raw :: F) := VariableRenaming.weaken Kind.raw
  let p := (guard (name (F:=.num :: .num :: F) ReturnCheck.output)).conj (ReturnCheck.test i)
  change ((p.existsFreeTop Kind.num).existsFreeTop Kind.num).renameFree ρ = _
  rw [renameExists,renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  let τ : VariableRenaming (.num :: .num :: F) (.num :: .num :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.lift ρ)
  exact congrArg₂ Formula.conj (renameGuard τ ReturnCheck.output) (renameTest ρ i)

/-- A raw witness and a guarded numerical name represent the same set. -/
def token (u : Variable F Kind.raw) : Form (.num :: F) :=
  (guard (name .here)).conj (nameEquality (.fvar (.there u)) (name .here))

def represents (u : Variable F Kind.raw) : Form F := (token u).existsFreeTop Kind.num

def bind (Γ : Assumptions F) (u : Variable F Kind.raw) :=
  token u :: liftHyps .num Γ

def pair (Γ : Assumptions F) (x y : Variable F Kind.raw) :=
  bind (bind Γ x) (.there y)

private theorem tokenRank (u : Variable F Kind.raw) : formulaRank (token u) ≤ 18 :=
  max_le (show 11 ≤ 18 by decide) (erank _ _)

private theorem shiftToken (u : Variable F Kind.raw) :
    (token u).weakenFree Kind.num = (guard (name (.there .here))).conj
      (nameEquality (.fvar (.there (.there u))) (name (.there .here))) := by
  rw [show (token u).weakenFree Kind.num =
    inst (token u) (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  let σ : Actual (.num :: F) (.num :: .num :: F) :=
    VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

private theorem shiftRep (u : Variable F Kind.raw) :
    (represents u).weakenFree Kind.num = represents (.there u) := by
  let ρ : VariableRenaming F (Kind.num :: F) := VariableRenaming.weaken Kind.num
  change ((token u).existsFreeTop Kind.num).renameFree ρ = _
  rw [renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  rw [show (token u).renameFree (VariableRenaming.lift ρ) =
    inst (token u) (VariableSubstitution.of_renaming (VariableRenaming.lift ρ))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  let σ : Actual (.num :: F) (.num :: .num :: F) :=
    VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
  exact congrArg₂ Formula.conj (subst_guard (name .here) σ)
    (subst_nameEquality (.fvar (.there u)) (name .here) σ)

theorem outputGuard (Γ : Assumptions F) (x y : Variable F Kind.raw) :
    Deduction (pair Γ x y) (guard (name ReturnCheck.output)) 32 3 := by
  have a : Deduction (bind Γ x) (token x) 0 0 := .hyp .here
  have b := a.lift .num
  rw [shiftToken] at b
  have h := erank (.fvar (.there (.there x))) (name (F:=.num :: .num :: F) (.there .here))
  apply (b.left.weaken _).enlarge _ le_rfl
  simp only [formulaRank,rank_guard]
  omega

private theorem select {u : Variable F Kind.raw} {p : Form (.num :: F)}
    {e : Nat} (room : 64 ≤ k) (rank : formulaRank p ≤ 28)
    (h : Deduction Γ (represents u) k d) (b : Deduction (bind Γ u) p k e) :
    Deduction Γ (p.existsFreeTop Kind.num) k (max d (e+4)+1) := by
  obtain ⟨t,r,a⟩ := b
  have w : Deduction (bind Γ u) ((p.existsFreeTop Kind.num : Form F).weakenFree Kind.num) k (e+1) :=
    ⟨t.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  apply (Deduction.exE (b:=token u) (q:=p.existsFreeTop Kind.num) h w).enlarge _ le_rfl
  have m := tokenRank u
  rw [formulaRank_ex]
  change max k (max k (max _ (max 0 _ + 1) + 4)) ≤ k
  omega

theorem assemble (i : Variable F Kind.num) (x y : Variable F Kind.raw)
    (room : 64 ≤ k) (low : 3 ≤ d)
    (a : Deduction Γ (represents x) k d) (b : Deduction Γ (represents y) k d)
    (test : Deduction (pair Γ x y) (ReturnCheck.test i) k d) :
    Deduction Γ (ReturnCheck.guarded i) k (d+12) := by
  let p := (guard (name (F:=.num :: .num :: F) ReturnCheck.output)).conj (ReturnCheck.test i)
  have r := ReturnCheck.test_rank i
  have s : formulaRank p ≤ 28 := max_le (show 11 ≤ 28 by decide) r
  have g := (outputGuard Γ x y).enlarge (show 32 ≤ k by omega) low
  have v : Deduction (pair Γ x y) p k (d+2) := by
    apply (g.andI test).enlarge
    · simp only [formulaRank,rank_guard]; omega
    · omega
  have c := b.lift .num
  rw [shiftRep] at c
  have w := select room s (c.weaken (token x)) v
  have t : formulaRank (p.existsFreeTop Kind.num) ≤ 28 := by
    rw [formulaRank_ex]
    exact max_le (by decide) s
  exact (select room t a w).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Positive
end
