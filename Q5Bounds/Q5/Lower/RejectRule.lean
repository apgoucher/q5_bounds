import Q5Bounds.Q5.Lower.RejectPath

/-!
# Local certificates of malformed inference steps

Register 6 is the current line's header, 7 its tag and 8 its payload.
Each test exhibits the decomposition before comparing the fields. Thus a
search bound too small to see a field can never be a reason to reject.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Coding (pair)
open CodePair (join join_eq)
open ProofCode (tree)
open LineCode (formula)
variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

theorem Safe.either {p q : P} (l : Safe T p) (r : Safe T q) : Safe T (.either p q) := by
  intro G b D L ρ node fields bad
  exact Or.elim bad (l D L ρ node fields) (r D L ρ node fields)

private theorem header (D : HilbertDerivation T F a) :
    ∃ tail, tree D = join (join F.length (formula a)) tail := by
  rw [tree.eq_def]
  exact ⟨_,rfl⟩

private theorem logicalTag (ax : HilbertBaseAxiom lang a) :
    ProofCode.tag ax ≤ 26 := by cases ax <;> simp [ProofCode.tag]

private theorem smaller {x y L : Nat} (h : join x y < L) : x < L ∧ y < L :=
  ⟨lt_of_le_of_lt (Nat.left_le_pair ..) h,lt_of_le_of_lt (Nat.right_le_pair ..) h⟩

private def line (n p tail : E) : E := pair (pair n p) tail
private def tagIs (k : Nat) : P := .eq (.var 7) (.lit k)

/-- The right child must have the header (i, A → B), where the parent
header is (i, B) and the left child concludes A in the same context. -/
def badMP : P :=
  .both (tagIs 28) <|
    .ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 <|
      .both (.eq (.var 6) (pair (E.var 9) (.var 10))) <|
      .both (.eq (.var 8) (pair (line (.var 11) (.var 12) (.var 13))
        (pair (E.var 14) (.var 15)))) <|
      .neg (.both (.eq (.var 11) (.var 9)) (.eq (.var 14)
        (pair (E.var 9) (pair (E.lit 7) (pair (E.var 12) (.var 10))))))))))))

def MismatchMP (h k v : Nat) : Prop :=
  k = 28 ∧ ∃ i b j a l g r, h = join i b ∧ v = join (join (join j a) l) (join g r) ∧
    ¬ (j = i ∧ g = join i (join 7 (join a b)))

private theorem mp_fields (L : Nat) (ρ : Nat → Nat) :
    badMP.limited L ρ ↔ ρ 7 = 28 ∧
      ∃ i, i < L ∧ ∃ b, b < L ∧ ∃ j, j < L ∧ ∃ a, a < L ∧
      ∃ l, l < L ∧ ∃ g, g < L ∧ ∃ r, r < L ∧
      ρ 6 = join i b ∧ ρ 8 = join (join (join j a) l) (join g r) ∧
      ¬ (j = i ∧ g = join i (join 7 (join a b))) := by rfl

theorem mp_sound {L : Nat} {ρ : Nat → Nat} (hit : badMP.limited L ρ) :
    MismatchMP (ρ 6) (ρ 7) (ρ 8) := by
  obtain ⟨k,i,_,b,_,j,_,a,_,l,_,g,_,r,_,facts⟩ := (mp_fields L ρ).mp hit
  exact ⟨k,i,b,j,a,l,g,r,facts⟩

/-- The local test detects every such mismatch at the very bound
that was already used to read the current header and payload. -/
theorem mp_iff {L : Nat} {ρ : Nat → Nat} (h : ρ 6 < L) (v : ρ 8 < L) :
    badMP.limited L ρ ↔ MismatchMP (ρ 6) (ρ 7) (ρ 8) := by
  refine ⟨mp_sound,?_⟩
  rintro ⟨k,i,b,j,a,l,g,r,eh,ev,bad⟩
  rw [eh] at h
  rw [ev] at v
  obtain ⟨hi,hb⟩ := smaller h
  obtain ⟨hl,hr⟩ := smaller v
  obtain ⟨hja,hll⟩ := smaller hl
  obtain ⟨hj,ha⟩ := smaller hja
  obtain ⟨hg,hrr⟩ := smaller hr
  exact (mp_fields L ρ).mpr ⟨k,i,hi,b,hb,j,hj,a,ha,l,hll,g,hg,r,hrr,eh,ev,bad⟩

theorem badMP_safe : Safe T badMP := by
  intro G b D L ρ node fields hit
  obtain ⟨k,i,c,j,p,l,g,r,h,v,bad⟩ := mp_sound hit
  have e := node.symm.trans fields
  rw [h,k,v] at e
  cases D <;> rw [tree] at e <;> simp only [join_eq] at e
  case logical_axiom ax =>
    have t := logicalTag ax
    omega
  case modus_ponens left right =>
    obtain ⟨s,hs⟩ := header left
    obtain ⟨t,ht⟩ := header right
    simp only [hs,ht,formula,join_eq] at e
    exact bad ⟨e.2.2.1.1.1.symm.trans e.1.1,by rw [← e.2.2.2.1,← e.1.1,← e.2.2.1.1.2,← e.1.2]⟩
  all_goals omega

/- All three unary rules preserve the outermost constructor of the
premise formula. For generalisation, look under the new quantifier. -/

private theorem sameTag {B G C H : SortContext lang} (p : Formula lang B G)
    (σ : Substitution lang B G C H) {i j x y : Nat}
    (old : formula p = join i x) (new : formula (p.substitute σ) = join j y) :
    i = j := by
  cases σ with
  | id => exact (join_eq.mp (old.symm.trans new)).1
  | map b f =>
    cases p <;>
      simp only [Formula.substitute, Formula.substituteMapped, formula, join_eq] at old new <;>
      exact old.1.symm.trans new.1

private theorem genTag {s : lang.SortSymbol} (p : OpenFormula lang (s :: F))
    {a b c d u : Nat} (old : formula p = join a b)
    (new : formula (p.forallFreeTop s) = join c (join d u)) :
    c = 9 ∧ d = a := by
  rw [Formula.forallFreeTop, formula, join_eq] at new
  exact ⟨new.1.symm,(sameTag p Substitution.abstractFreeTop old new.2).symm⟩

private theorem weakeningTag (s : lang.SortSymbol) (p : OpenFormula lang F)
    {a b c u : Nat} (old : formula (p.weakenFree s) = join a b)
    (new : formula p = join c u) : c = a := by
  let σ : VariableSubstitution lang F [] (s :: F) := VariableSubstitution.of_renaming (σ := lang) (bound := [])
    (VariableRenaming.weaken (Γ := F) s)
  apply sameTag p (Substitution.free_map σ) new
  exact (congrArg formula (Formula.substituteMapped_of_renaming
    (VariableRenaming.weaken s) p)).trans old

private theorem substHeader {G : SortContext lang}
    (σ : VariableSubstitution lang F [] G) {i x : Nat}
    (code : LineCode.subst σ = join i x) :
    (F.length = 0 → join i x = 0) ∧ (0 < F.length → i = 1) := by
  cases F with
  | nil => exact ⟨fun _ => code.symm,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | cons s F =>
    rw [LineCode.subst, join_eq] at code
    exact ⟨fun h => by simp at h,fun _ => code.1.symm⟩

/-- Parent header (i, (p, (u, d))) and child header (j, (a, l)).
For a binder, check the extra slot and the outer constructor. For a
substitution, check the constructor and the empty or cons list header. -/
def badUnary : P :=
  let i := E.var 9
  let p := E.var 10
  let u := E.var 11
  let d := E.var 12
  let j := E.var 13
  let a := E.var 14
  let premise := line j (pair a (E.var 15)) (.var 16)
  let binder := P.both (.eq (.var 8) premise)
    (.both (.either (tagIs 29) (tagIs 30))
      (.neg (.both (.eq j (.bin .add i (.lit 1)))
        (.both (.imp (tagIs 29) (.both (.eq p (.lit 9)) (.eq u a)))
          (.imp (tagIs 30) (.eq p a))))))
  let subst := pair (E.var 17) (E.var 18)
  let substitution := P.both (tagIs 31)
    (.ex 17 (.ex 18 (.both (.eq (.var 8) (pair subst premise))
      (.neg (.both (.eq p a)
        (.both (.imp (.eq j (.lit 0)) (.eq subst (.lit 0)))
          (.imp (.lt (.lit 0) j) (.eq (.var 17) (.lit 1)))))))))
  .ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16
    (.both (.eq (.var 6) (pair i (pair p (pair u d)))) (.either binder substitution)))))))))

private theorem unary_fields (L : Nat) (ρ : Nat → Nat) :
    badUnary.limited L ρ →
      ∃ i p u d j a l t, ρ 6 = join i (join p (join u d)) ∧
        ((ρ 8 = join (join j (join a l)) t ∧ (ρ 7 = 29 ∨ ρ 7 = 30) ∧
          ¬(j = i+1 ∧ (ρ 7 = 29 → p = 9 ∧ u = a) ∧ (ρ 7 = 30 → p = a))) ∨
        (ρ 7 = 31 ∧ ∃ x y, ρ 8 = join (join x y) (join (join j (join a l)) t) ∧
          ¬(p = a ∧ (j = 0 → join x y = 0) ∧ (0 < j → x = 1)))) := by
  intro hit
  change ∃ i, i < L ∧ ∃ p, p < L ∧ ∃ u, u < L ∧ ∃ d, d < L ∧ ∃ j, j < L ∧
    ∃ a, a < L ∧ ∃ l, l < L ∧ ∃ t, t < L ∧ ρ 6 = join i (join p (join u d)) ∧
    ((ρ 8 = join (join j (join a l)) t ∧ (ρ 7 = 29 ∨ ρ 7 = 30) ∧
      ¬(j = i+1 ∧ (ρ 7 = 29 → p = 9 ∧ u = a) ∧ (ρ 7 = 30 → p = a))) ∨
    (ρ 7 = 31 ∧ ∃ x, x < L ∧ ∃ y, y < L ∧ ρ 8 = join (join x y) (join (join j (join a l)) t) ∧
      ¬(p = a ∧ (j = 0 → join x y = 0) ∧ (0 < j → x = 1)))) at hit
  obtain ⟨i,_,p,_,u,_,d,_,j,_,a,_,l,_,t,_,h,fail⟩ := hit
  refine ⟨i,p,u,d,j,a,l,t,h,?_⟩
  rcases fail with b | ⟨k,x,_,y,_,v⟩
  · exact .inl b
  · exact .inr ⟨k,x,y,v⟩

theorem badUnary_safe : Safe T badUnary := by
  intro G b D L ρ node fields hit
  obtain ⟨i,p,u,d,j,c,l,t,h,fail⟩ := unary_fields L ρ hit
  have large : 29 ≤ ρ 7 := by
    rcases fail with ⟨_,k,_⟩ | ⟨k,_⟩ <;> omega
  have e := node.symm.trans fields
  rw [h] at e
  cases D <;> rw [tree] at e <;> simp only [join_eq] at e
  case logical_axiom ax =>
    have small := logicalTag ax
    omega
  case forall_generalization body =>
    rcases fail with ⟨v,_,bad⟩ | ⟨k,_⟩
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq] at f
      exact bad ⟨by rw [← f.1.1,← e.1.1]; rfl,fun _ => genTag _ f.1.2 e.1.2,fun k => by omega⟩
    · omega
  case free_strengthening body =>
    rcases fail with ⟨v,_,bad⟩ | ⟨k,_⟩
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq] at f
      exact bad ⟨by rw [← f.1.1,← e.1.1]; rfl,fun k => by omega,fun _ => weakeningTag _ _ f.1.2 e.1.2⟩
    · omega
  case free_substitution body σ =>
    rcases fail with ⟨_,k,_⟩ | ⟨_,x,y,v,bad⟩
    · omega
    · obtain ⟨_,lineEq⟩ := header body
      have f := e.2.2.trans v
      rw [lineEq,join_eq,join_eq,join_eq] at f
      apply bad
      rw [← f.2.1.1]
      exact ⟨(sameTag _ (Substitution.free_map σ) f.2.1.2 e.1.2).symm,substHeader σ f.1⟩
  all_goals omega

/-- Local checks for rule tags, the complete MP relation on headers,
and the context and outer constructors of the unary inferences. -/
def badRule : P := .either badTag (.either badMP badUnary)

theorem badRule_safe : Safe T badRule :=
  badTag_safe.either (badMP_safe.either badUnary_safe)

theorem rule_rejector : Rejector T (report badRule) := rejector badRule_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
