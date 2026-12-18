import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
import Q5Bounds.Q5.Lower.Frontend.UniformScreen

/-! # Opening the seven searches in the bounded reflection script

The proof takes the negative hypothesis for the whole test from the
critical graph context. It supplies a separate hypothesis for each
search, without changing the input or imposing a common search bound.
Each path report stays under its own quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeChecks
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (noRejection inputScope testDepth)
open MatrixEval RejectPath
open private rejectAt atOutput from Q5Bounds.Q5.Lower.Frontend.Uniform
open private rank_instantiate rank_num rank_result
  from Q5Bounds.Q5.Lower.Frontend.UniformRank

def absent (p : P) := noRejection (Uniform.table p)

/-- Read the actual disjunction tree from the outside in. -/
def branches : List P :=
  [compareRoot, RejectRoot.Numeric.bad, report TheoryCode.bad,
   report Unary.bad, report Inst.bad, report unannotated]

def tests : List P := branches ++ [RejectRoot.badRoot]

private def combined (base : P) : List P → P
  | [] => base
  | p :: ps => .either (combined base ps) p

theorem divided : MatrixEval.reject = combined RejectRoot.badRoot branches := rfl

private theorem rank_absent (p : P) :
    formulaRank (absent p) ≤ testDepth p + 1 := by
  rw [absent,noRejection,formulaRank,rejectAt,rank_instantiate,formulaRank,
      rank_num,Nat.zero_max,Uniform.rank_atInput]
  exact Nat.add_le_add_right (Uniform.table_rank p) 1

variable {Γ : Assumptions inputScope} {h : Nat}

private theorem split (a b : P) (depth : testDepth (.either a b) ≤ 42)
    (d : Deduction Γ (absent (.either a b)) 47 h) (low : 10 ≤ h) :
    Deduction Γ (absent a) 47 (h + 4) ∧ Deduction Γ (absent b) 47 (h + 4) := by
  obtain ⟨p,r,s⟩ := d
  obtain ⟨l,u⟩ := Uniform.exclusions (Uniform.table a) (Uniform.table b) p
  have room : max (formulaRank (Uniform.table a)) (formulaRank (Uniform.table b)) + 5 ≤ 47 :=
    Nat.add_le_add_right ((max_le_max (Uniform.table_rank a) (Uniform.table_rank b)).trans
      (show max (testDepth a) (testDepth b) ≤ 42 by rwa [testDepth] at depth)) 5
  have step : max 10 (p.height + 4) ≤ h + 4 := by omega
  exact ⟨⟨l.proof,l.rank.trans (max_le r room),l.height.trans step⟩,
    ⟨u.proof,u.rank.trans (max_le r room),u.height.trans step⟩⟩

private theorem descend (base : P) (ps : List P)
    (depth : testDepth (combined base ps) ≤ 42)
    (d : Deduction Γ (absent (combined base ps)) 47 h) (low : 10 ≤ h) :
    ∀ p ∈ ps ++ [base], Deduction Γ (absent p) 47 (h + 4 * ps.length) ∧
      formulaRank (absent p) ≤ 43 := by
  induction ps generalizing h with
  | nil =>
    intro p hp
    have e : p = base := by simpa using hp
    subst p
    exact ⟨d,(rank_absent base).trans (Nat.add_le_add_right depth 1)⟩
  | cons q qs ih =>
    obtain ⟨l,r⟩ := split (combined base qs) q depth d low
    rw [combined,testDepth,max_le_iff] at depth
    intro p hp
    rw [List.cons_append,List.mem_cons] at hp
    rw [List.length_cons]
    rcases hp with rfl | hp
    · exact ⟨r.enlarge le_rfl (by omega),(rank_absent p).trans (Nat.add_le_add_right depth.2 1)⟩
    · obtain ⟨t,v⟩ := ih depth.1 l (by omega) p hp
      exact ⟨t.enlarge le_rfl (by omega),v⟩

/-- All seven deductions start from the same graph scope and input. -/
theorem exclusion (p : P) (hp : p ∈ tests) :
    Deduction Critical.context (absent p) 47 34 ∧ formulaRank (absent p) ≤ 43 := by
  have top : Deduction Critical.context (absent MatrixEval.reject) 47 10 :=
    ⟨.hyp .here,show 0 ≤ 47 by decide,show 0 ≤ 10 by decide⟩
  exact descend RejectRoot.badRoot branches reject_depth.le top (by decide) p hp

/-- Hypotheses for the input code, in the order of the disjunctions. -/
def clauses : Assumptions inputScope := tests.map absent

def opened : Assumptions inputScope := clauses ++ Critical.context

/- Pointwise use of a clause. The bound is supplied here, so different
uses of the same hypothesis may use different terms. -/
private theorem lookup {F : Ctx} {Δ : Assumptions F} {a : Form F} (atSlot : a ∈ Δ) :
    Nonempty (Ref Δ a) := by
  induction atSlot with
  | head => exact ⟨.here⟩
  | tail _ _ ih =>
    obtain ⟨i⟩ := ih
    exact ⟨.there i⟩

private theorem deny {F : Ctx} {Δ : Assumptions F} (b : Formula language [.num] F)
    (small : formulaRank b ≤ 42) (L : Expr F .num)
    (slot : (Formula.existsE (σ := language) Kind.num b).neg ∈ Δ) :
    Deduction Δ (b.instantiateTop L).neg 47 5 := by
  obtain ⟨i⟩ := lookup slot
  refine ⟨.notI (.contradiction (.exIBound b L (.hyp .here)) ((Proof.hyp i).weaken _)),?_,?_⟩
  · simp only [Proof.notI,Proof.rank,Proof.rank_contradiction,Proof.rank_exIBound,
      formulaRank,rank_num,rank_instantiate]
    omega
  · simp only [Proof.notI,Proof.height,Proof.height_contradiction,Proof.height_exIBound]
    decide

theorem available (p : P) (hp : p ∈ tests) : absent p ∈ opened :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

private def test (p : P) : Formula language [.num] inputScope :=
  atOutput (Uniform.atInput (Uniform.table p)) Uniform.input

private theorem rank_test (p : P) (hp : p ∈ tests) : formulaRank (test p) ≤ 42 := by
  have r := (exclusion p hp).2
  change formulaRank (Formula.existsE (σ := language) Kind.num (test p)).neg ≤ 43 at r
  rw [formulaRank,formulaRank,rank_num,Nat.zero_max] at r
  omega

/-- Place a search under the current assignment of the input and graph
parameters. The numerical search bound is still a bound variable. -/
def searchIn {F : Ctx} (p : P) (σ : Actual inputScope F) : Formula language [.num] F :=
  (test p).substituteFree (VariableSubstitution.weakenBound (σ := language) Kind.num σ)

/-- A search bound may mention a witness introduced after the context
was opened. No branch needs to anticipate the term for that witness. -/
theorem atLaterLimit {F : Ctx} (p : P) (hp : p ∈ tests) (σ : Actual inputScope F)
    (extra : Assumptions F) (L : Expr F .num) :
    Deduction (extra ++ opened.map (fun a => a.substituteFree σ))
      ((searchIn p σ).instantiateTop L).neg 47 5 := by
  have r : formulaRank (searchIn p σ) ≤ 42 :=
    (formulaRank_subst (test p) (.free_map (VariableSubstitution.weakenBound
      (σ := language) Kind.num σ))).le.trans (rank_test p hp)
  apply deny _ r
  refine List.mem_append_right _ (List.mem_map.mpr ⟨absent p,available p hp,?_⟩)
  change ((Formula.existsE (σ := language) Kind.num (test p)).neg.substituteFree σ) = _
  simp only [Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped,VariableSubstitution.liftBound_boundId,searchIn]

private theorem priced (q : Form inputScope) (hq : q ∈ clauses) :
    Deduction Critical.context q 47 34 ∧ formulaRank q ≤ 43 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact exclusion p hp

private theorem push {a : Form inputScope} (d : Deduction Γ a 47 34)
    (ps : Assumptions inputScope) :
    Deduction (ps ++ Γ) a 47 (34 + ps.length) := by
  induction ps with
  | nil => exact d
  | cons p ps ih =>
    obtain ⟨t,r,s⟩ := ih
    refine ⟨t.weaken p,?_,?_⟩
    · rw [Proof.rank]; exact r
    · rw [Proof.height,List.length_cons]; omega

private theorem cuts {a : Form inputScope} (ps : Assumptions inputScope)
    (all : ∀ p ∈ ps, Deduction Γ p 47 34 ∧ formulaRank p ≤ 43)
    {k d : Nat} (body : Deduction (ps ++ Γ) a k d) :
    Deduction Γ a (max (max 47 (formulaRank a + 2)) k)
      (max (34 + ps.length) d + 2 * ps.length) := by
  induction ps generalizing k d with
  | nil =>
    exact body.enlarge (le_max_right ..) (by simp only [List.length_nil]; omega)
  | cons p ps ih =>
    obtain ⟨e,ep⟩ := all p (.head _)
    obtain ⟨u,ur,uh⟩ := push e ps
    obtain ⟨t,tr,th⟩ := body
    have lower : Deduction (ps ++ Γ) a (max (max 47 (formulaRank a + 2)) k)
        (max (34 + ps.length) (d + 1) + 1) := by
      refine ⟨u.cut t,?_,?_⟩
      · rw [Proof.rank_cut,formulaRank]
        omega
      · rw [Proof.height_cut]
        omega
    apply (ih (fun q hq => all q (.tail _ hq)) lower).enlarge
    · omega
    · rw [List.length_cons]; omega

/-- A consumer may use each clause any number of times. Discharge
the seven assumptions by cutting their deductions into that consumer. -/
theorem deployAny {a : Form inputScope} {k d : Nat} (body : Deduction opened a k d) :
    Deduction Critical.context a (max (max 47 (formulaRank a + 2)) k) (max 41 d + 14) :=
  cuts clauses priced body

theorem deploy {a : Form inputScope} {k d : Nat}
    (rank : formulaRank a ≤ 45) (body : Deduction opened a k d) :
    Deduction Critical.context a (max 47 k) (max 41 d + 14) :=
  (deployAny body).enlarge (by omega) le_rfl

private theorem conclusionRank : formulaRank Critical.conclusion ≤ 45 := by
  rw [Critical.conclusion,Uniform.accepted,rank_result,show formulaRank Uniform.guard = 11 from rfl,
    Uniform.rank_atInput]
  exact max_le (by decide) (Uniform.check_rank.trans (by decide))

theorem discharge {k : Nat} (body : Deduction opened Critical.conclusion k k) :
    Deduction Critical.context Critical.conclusion (max 41 k + 14) (max 41 k + 14) :=
  (deploy conclusionRank body).enlarge (by omega) le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeChecks
