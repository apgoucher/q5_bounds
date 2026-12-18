import Q5Bounds.Q5.Lower.Frontend.Uniform

/-! Symbolic rank of the two branches of the verifier. The large
evaluation predicate is a parameter until the last application. -/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open Q5Bounds.Frontend.Proof
open private Test PairTest keep includeLeft includeRight openOutput result accept rejectAt
  atOutput split underSetup from Q5Bounds.Q5.Lower.Frontend.Uniform

variable {G : Ctx} {Γ : Assumptions G}

private theorem rank_mapped {B C H : Ctx} (p : Formula language B G)
    (β : VariableSubstitution language B C H) (σ : VariableSubstitution language G C H) :
    formulaRank (p.substituteMapped β σ) = formulaRank p := formulaRank_subst p (.map β σ)

private theorem rank_num : sortRank Kind.num = 0 := rfl

private theorem rank_keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    (keep b h).rank = max h.rank (formulaRank b + 2) := by
  let R := (Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b).symm
  let e := congrArg (Formula.weakenFree (σ := language) Kind.num) R
  unfold keep
  erw [rank_mpr e,rank_exIHere,formulaRank_open,rank_num,Nat.zero_max]

private theorem rank_includeLeft (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    (includeLeft a b h).rank = max h.rank (max (formulaRank a) (formulaRank b) + 5) := by
  erw [includeLeft,rank_exEBound,rank_keep,orL]
  simp only [rank,formulaRank,formulaRank_open,rank_mapped,rank_num,Nat.zero_max]
  omega

private theorem rank_includeRight (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    (includeRight a b h).rank = max h.rank (max (formulaRank a) (formulaRank b) + 5) := by
  erw [includeRight,rank_exEBound,rank_keep,orR]
  simp only [rank,formulaRank,formulaRank_open,rank_mapped,rank_num,Nat.zero_max]
  omega

private theorem rank_openOutput (a : PairTest G) :
    formulaRank (openOutput a) = formulaRank a :=
  by rw [openOutput,rank_mapped]

private theorem rank_atOutput (a : PairTest G) (x : Expr G .num) :
    formulaRank (atOutput a x) = formulaRank a :=
  by rw [atOutput,rank_mapped]

private theorem rank_result (I : Test G) (a : PairTest G) :
    formulaRank (result I a) = max (formulaRank I) (formulaRank a) := by
  simp only [result,formulaRank,rank_num,Nat.zero_max]

private theorem dist (a b c : Nat) : max a b + c = max (a + c) (b + c) := by omega

private theorem rank_accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    (accept I a b d).rank ≤
      max d.rank (max (formulaRank I) (max (formulaRank a) (formulaRank b)) + 5) := by
  unfold accept
  erw [rank_exEBound,rank_keep,rank_andI,rank_includeRight,rank_left,rank_right]
  apply max_le_max le_rfl
  simp only [rank,formulaRank,formulaRank_open,rank_num,rank_openOutput,rank_mapped,rank_result,Nat.zero_max]
  generalize formulaRank I = i
  generalize formulaRank a = j
  generalize formulaRank b = k
  simp only [dist, max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rank_cases (p q : Form G) (l : Proof (p :: Γ) q) (r : Proof (p.neg :: Γ) q)
    (h : formulaRank p ≤ formulaRank q) :
    (Proof.byCases p l r).rank ≤ max r.rank (max l.rank (formulaRank q + 5)) := by
  simp only [Proof.byCases,rank,formulaRank]
  generalize formulaRank p = a at *
  generalize formulaRank q = b at *
  simp only [dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rank_instantiate (p : Test G) (x : Expr G .num) :
    formulaRank (p.instantiateTop x) = formulaRank p := formulaRank_subst p _

private theorem rank_split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (valid : Proof ((rejectAt x a).neg :: I.instantiateTop x :: Γ) (result I b)) :
    (split I a b x (.hyp .here) valid).rank ≤
      max valid.rank (max (formulaRank I) (max (formulaRank a) (formulaRank b)) + 5) := by
  unfold split
  refine (rank_cases _ _ _ _ ?_).trans (max_le (rank_accept ..) (max_le (le_trans ?_ (le_max_right ..))
    (le_trans ?_ (le_max_right ..))))
  · rw [rejectAt,rank_instantiate,formulaRank,rank_num,Nat.zero_max,rank_result,formulaRank]
    omega
  · erw [rank_exIBound,rank_andI,rank_includeLeft]
    simp only [rank,formulaRank,rank_num,rank_mapped,rank_atOutput,Nat.zero_max]
    generalize formulaRank I = i
    generalize formulaRank a = j
    generalize formulaRank b = k
    simp only [dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · rw [rank_result,formulaRank]

private theorem rank_under (p : Table) (F : Ctx) :
    formulaRank (underSetup p F) = formulaRank p := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    simp only [underSetup,VariableRenaming.lift_id]
    exact (formulaRank_weaken (underSetup p F) i).trans ih

theorem rank_atInput (p : Table) : formulaRank (atInput p) = formulaRank p := by
  rw [atInput,rank_mapped,rank_under]

private theorem rank_guard : formulaRank guard = 11 := rfl

private theorem rank_intro_step {p q : Form G} (d : Proof (p :: Γ) q) :
    d.intro.rank = max d.rank (formulaRank (p.imp q)) := by rw [rank]

private theorem rank_terminal (a b : Table) :
    formulaRank ((guard.instantiateTop input).imp (result guard ((atInput a).disj (atInput b)))) + 2 ≤
      max 11 (max (formulaRank a) (formulaRank b)) + 5 := by
  rw [formulaRank,rank_instantiate,rank_result,formulaRank,rank_atInput,rank_atInput,rank_guard]
  omega

private theorem viaEquality {p q : Form G} {N : Nat} (eq : p = q)
    (cost : formulaRank q + 2 ≤ N) : formulaRank p + 2 ≤ N := eq.symm ▸ cost

end Q5Bounds.Frontend.Uniform
