import Q5Bounds.Q5.Lower.Frontend.CodeChild
import Q5Bounds.Q5.Lower.Frontend.CodeInput

/-! # Strong induction on the model's own guarded numerical codes

An open predicate may mention parameters of any sort. The argument
of the raw induction is a name x. Its assertion says that the
predicate holds for every number i with ν(i) = x.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

open RawEventualStage (numeralLaw)
namespace Numeric

abbrev Pred (F : Ctx) := Form (.num :: F)
def keep (s : Kind) (P : Pred F) : Pred (s :: F) :=
  P.renameFree (VariableRenaming.lift (VariableRenaming.weaken s))

def same (F : Ctx) : Form (.num :: .raw :: F) := .equal (name .here) (.fvar (.there .here))
def atRaw (P : Pred F) : Form (.raw :: F) :=
  ((same F).imp (keep .raw P)).forallFreeTop Kind.num
def previous (P : Pred F) : Form (.num :: F) :=
  ((numLess top (.fvar (.there .here))).imp (keep .num P)).forallFreeTop Kind.num
def step (P : Pred F) : Form F :=
  ((guard (name .here)).imp ((previous P).imp P)).forallFreeTop Kind.num

theorem keep_rank (s : Kind) (P : Pred F) : formulaRank (keep s P) = formulaRank P := by
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename]
  rw [← Formula.substituteMapped_of_renaming _ P]
  exact formulaRank_subst P (Substitution.free_map (VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken s))))

theorem keep_atRaw (P : Pred F) (s : Kind) :
    underParam s (atRaw P) = atRaw (keep s P) := by
  unfold underParam atRaw
  rw [rename_forall]
  change Formula.forallFreeTop (σ := language) Kind.num ((same _).imp
    ((keep .raw P).renameFree (VariableRenaming.lift
      (VariableRenaming.lift (VariableRenaming.weaken s))))) = _
  simp only [keep, Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped_comp]
  congr 4
  funext _ i
  cases i <;> rfl

theorem keep_previous (P : Pred F) (s : Kind) :
    keep s (previous P) = previous (keep s P) := by
  unfold keep previous
  rw [rename_forall]
  change Formula.forallFreeTop (σ := language) Kind.num ((numLess top (.fvar (.there .here))).imp
    ((keep .num P).renameFree (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken s))))) = _
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename,Formula.renameMapped_comp]
  congr 4
  funext _ i
  cases i <;> rfl

theorem weaken_step (P : Pred F) (s : Kind) :
    (step P).weakenFree s = step (keep s P) := by
  unfold step
  rw [weaken_forall]
  change Formula.forallFreeTop (σ := language) Kind.num
    ((guard (name .here)).imp ((keep s (previous P)).imp (keep s P))) = _
  rw [keep_previous]

theorem keep_cancel (P : Pred F) :
    (keep .num P).instantiateFreeTop top = P := by
  simp only [keep,Formula.renameFree,Renaming.free,Formula.rename,Formula.instantiateFreeTop,
    Formula.substitute,Substitution.instantiateFreeTop]
  rw [← Formula.substituteMapped_of_renaming _ P, Formula.substituteMapped_comp]
  convert Formula.substituteMapped_id P using 2 <;> funext _ i <;> cases i <;> rfl

private noncomputable def liftRef {p : Form F} (s : Kind) (i : Ref Γ p) : Ref (liftHyps s Γ) (p.weakenFree s) := by
  induction i with
  | here => exact .here
  | there _ ih => exact .there ih

private def hit (i : Variable F Kind.num) : Pred F :=
  .equal (name .here) (name (.there i))

private theorem openAt (P : Pred F) (i : Variable F Kind.num) :
    (atRaw P).instantiateFreeTop (name i) = ((hit i).imp P).forallFreeTop Kind.num := by
  simp only [atRaw,keep,Formula.instantiateFreeTop,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.renameFree,Renaming.free,Formula.rename,Substitution.abstractFreeTop,
    Formula.substitute,Substitution.instantiateFreeTop,Formula.substituteMapped]
  rw [← Formula.substituteMapped_of_renaming _ P]
  simp only [Formula.substituteMapped_comp]
  congr 2
  congr 1
  funext _ j
  cases j <;> rfl

theorem read {d : Nat} {P : Pred F} (hp : formulaRank P ≤ k) (i : Variable F Kind.num)
    (e : Deduction Γ ((atRaw P).instantiateFreeTop (name i)) (k+32) d) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+32) (d+2) := by
  rw [openAt] at e
  have h := Deduction.allE (b := (hit i).imp P) e (number i)
  have e0 : Deduction Γ (Formula.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have a := Deduction.mp (p := Formula.equal (name i) (name i))
    (q := P.instantiateFreeTop (number i)) h e0
  apply a.enlarge
  · simp only [formulaRank,hit]; omega
  · omega

private theorem retain {x : Variable F Kind.raw} (s : Kind) (P : Pred F) :
    (below x (node (atRaw P))).weakenFree s =
      below (.there x) (node (atRaw (keep s P))) := by
  unfold below
  rw [weaken_forall]
  change Formula.forallFreeTop (σ := language) Kind.raw
    ((member top (.fvar (.there (.there x)))).imp (node (underParam s (atRaw P)))) = _
  rw [keep_atRaw]

private theorem raw_rank (P : Pred F) : formulaRank (atRaw P) ≤ formulaRank P + 4 := by
  rw [atRaw,formulaRank_all,formulaRank,keep_rank]
  simp only [same,formulaRank]
  omega

private theorem node_rank (P : Pred F) : formulaRank (node (atRaw P)) ≤ formulaRank P + 16 := by
  have h := raw_rank P
  simp only [node,H,formulaRank,rank_guard]
  omega

private theorem guardAt (j : Variable F Kind.num) (x : Variable F Kind.raw)
    (eq : Ref Γ (.equal (name j) (.fvar x))) (g : Ref Γ (guard (.fvar x))) :
    Deduction Γ (guard (name j)) 16 5 := by
  have a : Deduction Γ (.equal (name j) (name j)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction Γ (.equal (.fvar x) (name j)) 4 2 :=
    (Deduction.hyp eq).eqSubstBound (.equal (.bvar .here) (nu (.fvar j))) a
  obtain ⟨r,rr,rh⟩ := e
  let b : Proof Γ ((H F).instantiateFreeTop (.fvar x)) := .hyp g
  refine ⟨r.eqSubst (H F) b,?_,?_⟩
  · erw [rank_eqSubst]
    change max 0 (max r.rank (11+4)) ≤ _
    omega
  · erw [height_eqSubst]
    change max 0 (r.height+1) + 1 ≤ _
    omega

private theorem smallerAt (P : Pred F) (hp : formulaRank P ≤ k)
    (i j : Variable F Kind.num) (x : Variable F Kind.raw)
    (N : Ref Γ (numeralLaw F))
    (lt : Ref Γ (numLess (number i) (number j)))
    (eq : Ref Γ (.equal (name j) (.fvar x)))
    (ih : Ref Γ (below x (node (atRaw P)))) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+32) 19 := by
  have a := smaller (p := node (atRaw P))
    ((node_rank P).trans (Nat.add_le_add_right hp _)) i j x N lt eq ih
  have b := Deduction.right (p := guard (name i))
    (q := (atRaw P).instantiateFreeTop (name i)) a
  apply read hp i
  apply b.enlarge
  · have h := raw_rank P
    have he : formulaRank ((atRaw P).instantiateFreeTop (name i)) = formulaRank (atRaw P) :=
      formulaRank_subst _ _
    simp only [formulaRank,rank_guard,he]
    omega
  · decide

set_option maxHeartbeats 650000 in
private theorem history {P : Pred F} (hp : formulaRank P ≤ k)
    (N : Ref Γ (numeralLaw F)) :
    Deduction (same F :: liftHyps .num (scope Γ (atRaw P)))
      (previous (keep .raw P)) (k+32) 21 := by
  let Q := keep .raw P
  let B := same F :: liftHyps .num (scope Γ (atRaw P))
  let lt : Form (.num :: .num :: .raw :: F) := numLess top (.fvar (.there .here))
  let C := lt :: liftHyps .num B
  have nx : Ref (scope Γ (atRaw P)) (numeralLaw _) := .there (.there (liftRef .raw N))
  have ny : Ref B (numeralLaw _) := .there (liftRef .num nx)
  have N' : Ref C (numeralLaw _) := .there (liftRef .num ny)
  have h : Ref (scope Γ (atRaw P)) (below .here (node (atRaw Q))) := by
    have eq : children (node (atRaw P)) = below .here (node (atRaw Q)) := by
      change below .here (node (underParam .raw (atRaw P))) = _
      rw [keep_atRaw]
    rw [← eq]
    exact .there .here
  have h₁ : Ref B (below (.there .here) (node (atRaw (keep .num Q)))) := by
    rw [← retain]
    exact .there (liftRef _ h)
  have h₂ : Ref C (below (.there (.there .here)) (node (atRaw (keep .num (keep .num Q))))) := by
    rw [← retain]
    exact .there (liftRef _ h₁)
  have hk : formulaRank (keep .num (keep .num Q)) ≤ k := by
    unfold Q
    rwa [keep_rank,keep_rank,keep_rank]
  have c := smallerAt (Γ := C) (keep .num (keep .num Q)) hk .here (.there .here) (.there (.there .here)) N' .here (.there .here) h₂
  rw [keep_cancel] at c
  apply (Deduction.allI (Deduction.intro (p := lt) c)).enlarge
  · have lr : formulaRank lt = 0 := rfl
    simp only [Q,keep_rank,formulaRank,lr]
    omega
  · decide

private theorem rank_previous (P : Pred F) : formulaRank (previous P) ≤ formulaRank P + 5 := by
  rw [previous,formulaRank_all,formulaRank,keep_rank]
  change max 0 (formulaRank P + 1) + 1 + 2 ≤ _
  omega

private theorem useStep (P : Pred F) (hp : formulaRank P ≤ k)
    (prem : Deduction Γ (step P) k k) :
    Deduction (liftHyps .num Γ)
      ((guard (name .here)).imp ((previous P).imp P)) (k+32) (k+2) := by
  obtain ⟨d,r,h⟩ := prem
  let p := (guard (name (F := .num :: F) .here)).imp ((previous P).imp P)
  refine ⟨allEHere (p := p) (d.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    have u := rank_previous P
    simp only [formulaRank,rank_guard]
    omega
  · erw [height_allEHere,height_lift]
    omega

theorem rawStep (P : Pred F) (hp : formulaRank P ≤ k) (N : Ref Γ (numeralLaw F))
    (prem : Deduction Γ (step P) k k) :
    Deduction (scope Γ (atRaw P)) (atRaw P) (k+40) (k+40) := by
  let Q := keep .raw P
  have hq : formulaRank Q ≤ k := by unfold Q; rwa [keep_rank]
  have w := prem.lift .raw
  rw [weaken_step] at w
  have u : Deduction (scope Γ (atRaw P)) (step Q) (k+3) (k+3) :=
    ((w.weaken _).weaken _).enlarge (by omega) le_rfl
  have d := (useStep Q (hq.trans (by omega : k ≤ k+3)) u).weaken (same F)
  have g := guardAt (Γ := same F :: liftHyps .num (scope Γ (atRaw P)))
    .here (.there .here) .here (.there .here)
  have h := history hp N
  have c := (d.mp g).mp h
  apply (Deduction.allI (Deduction.intro c)).enlarge
  · simp only [same,formulaRank]
    omega
  · omega

/-- Strong induction with arbitrary class and graph parameters, restricted
to a guarded input. The step uses ordinary numerical order throughout.
No conversion of the formula P or its parameters is charged to a caller. -/
theorem applyAt (P : Pred F) (hp : formulaRank P ≤ k) (N : Ref Γ (numeralLaw F))
    (prem : Deduction Γ (step P) k k) (i : Variable F .num) (g : Ref Γ (guard (name i))) :
    Deduction Γ (P.instantiateFreeTop (number i)) (k+2*F.length+136)
      (k+2*F.length+Γ.length+136) := by
  have h := rawStep P hp N prem
  have hr := raw_rank P
  have rank : formulaRank (P.instantiateFreeTop (number i)) = formulaRank P := formulaRank_subst _ _
  have r : Deduction ((node (atRaw P)).instantiateFreeTop (name i) :: Γ)
      (P.instantiateFreeTop (number i)) (k+32) 3 := by
    apply read hp i (d := 1)
    apply (Deduction.right (p := guard (name i)) (q := (atRaw P).instantiateFreeTop (name i))
      (Deduction.hyp .here)).enlarge
    · have he : formulaRank ((atRaw P).instantiateFreeTop (name i)) = formulaRank (atRaw P) :=
        formulaRank_subst _ _
      simp only [formulaRank,rank_guard,he]
      omega
    · decide
  have main := run (k := k+40) (atRaw P) (by omega) h (name i) g (q := P.instantiateFreeTop (number i))
    (by omega) (r.enlarge (by omega) (by omega))
  exact main.enlarge (by omega) (by omega)
end Numeric
end Q5Bounds.Frontend.CodeInduction
