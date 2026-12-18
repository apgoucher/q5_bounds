import Q5Bounds.Q5.Lower.Frontend.CodeGraph
import Q5Bounds.Q5.Lower.Frontend.CodeLineApply

/-! # Ambient transfers under additional hypotheses and variables

Keep the quantified test until all local witnesses have been bound.
The resulting transfer allows arbitrary terms in the extended scope.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open GraphEntry (slots atSlot)
open private Q5Bounds.Frontend.paired Q5Bounds.Frontend.paired_at
  from Q5Bounds.Q5.Lower.Frontend.Transfer
open private Q5Bounds.Q5.Lower.GraphKit.onlyRaw Q5Bounds.Q5.Lower.GraphKit.lengths
  from Q5Bounds.Q5.Lower.GraphRank
open private Q5Bounds.Frontend.CodeInduction.Line.openAt
  from Q5Bounds.Q5.Lower.Frontend.CodeLineApply
open private bundleRank testRank from Q5Bounds.Q5.Lower.Frontend.CodeGraph

variable {F U : Ctx} {Γ : Assumptions F} {ι : VariableRenaming names F}
  {d h r n : Nat}

structure TestScope (Γ : Assumptions F) (ι : VariableRenaming names F) (d : Nat) : Prop where
  project : ∀ {t : Test}, t ∈ standard requests → Deduction Γ (t.statement.renameFree ι) 5961 d

namespace TestScope

theorem start : TestScope context (VariableRenaming.weaken Kind.num) 108 :=
  ⟨fun ht => test ht⟩

theorem weaken (s : TestScope Γ ι d) (p : Form F) : TestScope (p :: Γ) ι (d+1) :=
  ⟨fun ht => (s.project ht).weaken p⟩

theorem lift (s : TestScope Γ ι d) (k : Kind) :
    TestScope (liftHyps k Γ) (fun i => .there (ι i)) (d+1) := by
  constructor
  intro t ht
  have u := (s.project ht).lift k
  simp only [Formula.weakenFree, Formula.renameFree, Renaming.weakenFree, Renaming.free,
    Formula.rename, Formula.renameMapped_comp] at u ⊢
  exact u

private def args (ι : VariableRenaming names F) (τ : Actual U F) : Actual (U ++ names) F :=
  fun i => (CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U i).substituteMapped
    VariableSubstitution.boundId (fill τ)

private theorem onLeft {s : Kind} (ι : VariableRenaming names F) (i : Variable U s) :
    CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U (before names i) =
      .fvar (before F i) := by
  induction i with
  | here => rfl
  | there i ih =>
    simp only [before, CodeInduction.Line.extend, VariableSubstitution.liftFree, ih]
    rfl

private theorem onRight {s : Kind} (ι : VariableRenaming names F) (U : Ctx)
    (i : Variable names s) :
    CodeInduction.Line.extend (VariableSubstitution.of_renaming ι) U (GraphKit.after U i) =
      .fvar (GraphKit.after U (ι i)) := by
  induction U with
  | nil => rfl
  | cons k U ih =>
    simp only [GraphKit.after, CodeInduction.Line.extend, VariableSubstitution.liftFree, ih]
    rfl

private theorem first {s : Kind} (ι : VariableRenaming names F) (τ : Actual U F)
    (i : Variable U s) : args ι τ (before names i) = τ i := by
  unfold args
  rw [onLeft]
  exact fill_before τ i

private theorem last {s : Kind} (ι : VariableRenaming names F) (τ : Actual U F)
    (i : Variable names s) : args ι τ (GraphKit.after U i) = .fvar (ι i) := by
  unfold args
  rw [onRight]
  exact fill_after τ (ι i)

private theorem specialise (s : TestScope Γ ι d) (P : Form (U ++ names)) (τ : Actual U F)
    {t : Test} (ht : t ∈ standard requests) (eq : t.statement = quantify names U P) :
    Deduction Γ (P.substituteFree (args ι τ)) 5961 (d+2*U.length+1) := by
  have proof := s.project ht
  have bound := testRank bundleRank ht
  rw [eq,quantify_rank] at bound
  rw [eq,show (quantify names U P).renameFree ι =
      inst (quantify names U P) (VariableSubstitution.of_renaming ι)
      from (Formula.substituteMapped_of_renaming _ _).symm] at proof
  have applied := Q5Bounds.Frontend.CodeInduction.Line.openAt
    (p:=P) (VariableSubstitution.of_renaming ι) τ proof
  exact applied.enlarge (by omega) le_rfl

private theorem discharge {G : Ctx} {P : Form G} {α : Type} {k e : Nat}
    (is : List α) (gate : α → Gate G) (σ : Actual G F)
    (a : Deduction Γ ((guardList (is.map gate) P).substituteFree σ) k e)
    (facts : ∀ i, Deduction Γ ((gate i).test.substituteFree σ) r h) :
    Deduction Γ (P.substituteFree σ) (max k r) (max e h + is.length) := by
  induction is generalizing k e with
  | nil => exact a.enlarge (le_max_left ..) (le_max_left ..)
  | cons i is ih =>
    have step := Deduction.mp (p := (gate i).test.substituteFree σ)
      (q := (guardList (is.map gate) P).substituteFree σ) a (facts i)
    exact (ih step).enlarge (by omega) (by rw [List.length_cons]; omega)

private theorem move (s : TestScope Γ ι d) {P : Form U} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.move P closed ∈ standard requests) (ρ η : Actual U F)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (edges : ∀ i : Variable U .raw, Deduction Γ (edge (.fvar (ι .here)) (ρ i) (η i)) r h) :
    Deduction Γ ((inst P ρ).iff (inst P η)) (max 5961 r)
      (max (d + 2 * (slots U).length + 1) h + (indices U).length) := by
  let σ : Actual (slots U) F := Q5Bounds.Frontend.paired ρ η
  let gate := fun i : Variable U .raw =>
    GraphKit.Gate.link (label (slots U)) (GraphKit.source U i) (GraphKit.target U i)
  have all := s.specialise
    (GraphKit.transfer P (label (slots U)) (GraphKit.source U) (GraphKit.target U)) σ ht rfl
  have linked (i : Variable U .raw) : Deduction Γ ((gate i).test.substituteFree (args ι σ)) r h := by
    change Deduction Γ (edge (args ι σ (GraphKit.after (slots U) (F:=names) .here))
      (args ι σ (before names (atSlot false i))) (args ι σ (before names (atSlot true i)))) _ _
    rw [last, first, first]
    unfold σ
    rw [Q5Bounds.Frontend.paired_at, Q5Bounds.Frontend.paired_at]
    exact edges i
  have p := discharge (P := (inst P (GraphKit.source U)).iff (inst P (GraphKit.target U)))
    (indices U) gate (args ι σ) all linked
  have left : Eq (α := Actual U F) (fun i => (GraphKit.source U i).substituteMapped
      VariableSubstitution.boundId (args ι σ)) ρ := by
    funext k i
    change args ι σ (before names (atSlot false i)) = _
    rw [first]
    unfold σ
    rw [Q5Bounds.Frontend.paired_at]
    rfl
  have right : Eq (α := Actual U F) (fun i => (GraphKit.target U i).substituteMapped
      VariableSubstitution.boundId (args ι σ)) η := by
    funext k i
    cases k with
    | cls => exact (closed i).elim
    | num =>
      change args ι σ (before names (atSlot false i)) = _
      rw [first]
      unfold σ
      rw [Q5Bounds.Frontend.paired_at]
      exact same i
    | raw =>
      change args ι σ (before names (atSlot true i)) = _
      rw [first]
      unfold σ
      rw [Q5Bounds.Frontend.paired_at]
      rfl
  change Deduction Γ (((inst P (GraphKit.source U)).substituteFree (args ι σ)).iff
    ((inst P (GraphKit.target U)).substituteFree (args ι σ))) _ _ at p
  rw [inst_subst, inst_subst, left, right] at p
  exact p

end TestScope

open ScopeTransfer (actuals)

/-- Each of the n graph edges can be proved using the local branch hypotheses. -/
theorem ambientAtScope (s : TestScope Γ ι d) (P : HF.Formula n)
    (ht : ambientTest P ∈ standard requests) (ρ η : Fin n → Raw F)
    (edges : ∀ i, Deduction Γ (edge (.fvar (ι .here)) (ρ i) (η i)) r h) :
    Deduction Γ ((CodeInduction.Line.read P ρ).iff (CodeInduction.Line.read P η))
      (max 5961 r) (max (d + 4*n + 1) h + n) := by
  have links (i : Variable (ScopeTransfer.slots n) .raw) :
      Deduction Γ (edge (.fvar (ι .here)) (actuals n ρ i) (actuals n η i)) r h := by
    clear ht P
    induction n with
    | zero => cases i
    | succ n ih =>
      cases i with
      | here => exact edges 0
      | there j => exact ih (ρ ∘ Fin.succ) (η ∘ Fin.succ) (fun a => edges a.succ) j
  have a := s.move (P:=ambientPattern P)
    (closed := fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v)) ht
    (actuals n ρ) (actuals n η)
    (fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) links
  obtain ⟨guards,slots⟩ := Q5Bounds.Q5.Lower.GraphKit.lengths n
  refine a.enlarge le_rfl ?_
  rw [guards,slots]
  omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
end
