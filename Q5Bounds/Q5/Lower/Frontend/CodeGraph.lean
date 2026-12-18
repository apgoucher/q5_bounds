import Q5Bounds.Q5.Lower.Frontend.Bundle
import Q5Bounds.Q5.Lower.Frontend.Instantiate
import Q5Bounds.Q5.Lower.Frontend.Reflect
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
import Q5Bounds.Q5.Lower.Frontend.Costed
import Q5Bounds.Q5.Lower.Frontend.Transfer

/-! # Graph tests in the positive branch

A single projection supplies each test in the graph scope. For an
application, open its quantified variables and simultaneously substitute
their values in the input scope. These values can depend on the input.
-/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open Uniform (inputScope)

variable {t : Test}

private theorem bundleRank : formulaRank (bundle (standard requests)) + 1 ≤ 5960 :=
  (GraphKit.rank_le _).trans setupCost

private theorem projection (ts : List Test) (i : Fin ts.length) :
    Deduction (assumptions ts) (ts.get i).statement
      (formulaRank (bundle ts) + 2) (i.val + 1) := by
  let d : Proof (assumptions ts) (bundle ts) := .hyp .here
  refine ⟨d.testAt i,(d.rank_testAt i).trans (max_le (Nat.zero_le _) le_rfl),?_⟩
  rw [Proof.height_testAt]
  exact (congrArg (· + 1) (Nat.zero_add _)).le

private theorem paid {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (i : Fin ts.length) : Deduction (assumptions ts) (ts.get i).statement 5961 (i.val+1) :=
  (projection ts i).enlarge (Nat.succ_le_succ cost) le_rfl

private theorem project {p : Form names} (h : ∃ u ∈ standard requests, u.statement = p) :
    Deduction (assumptions (standard requests)) p 5961 105 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  exact (paid bundleRank i).enlarge le_rfl (i.isLt.trans_le count.le)

private theorem enter {p : Form names} {k d : Nat}
    (a : Deduction (assumptions (standard requests)) p k d) :
    Deduction context (p.weakenFree Kind.num) k (d+3) :=
  ((a.lift .num).weaken _).weaken _

theorem testAt (i : Fin (standard requests).length) :
    Deduction context (((standard requests).get i).statement.weakenFree Kind.num) 5961 (i.val + 4) :=
  enter (paid bundleRank i)

theorem test (ht : t ∈ standard requests) :
    Deduction context (t.statement.weakenFree Kind.num) 5961 108 :=
  enter (project ⟨t,ht,rfl⟩)

private theorem startFacts {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (len : ts.length = 105) : Deduction (assumptions ts) GraphKit.initial 5961 105 := by
  let d : Proof (assumptions ts) (bundle ts) := .hyp .here
  refine ⟨d.initialFacts,d.rank_initialFacts.trans (max_le (Nat.zero_le _)
    (Nat.succ_le_succ cost)),?_⟩
  rw [Proof.height_initialFacts]
  exact (Nat.zero_add _).le.trans len.le

theorem initialFacts : Deduction context (GraphKit.initial.weakenFree Kind.num) 5961 108 :=
  enter (startFacts bundleRank count)

theorem inRequests (ht : t ∈ requests) : t ∈ standard requests :=
  List.mem_append_right _ (.tail _ ht)

theorem inOrders (ht : t ∈ Orders.tests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

theorem inLift (ht : t ∈ liftTests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_right _ ht))

theorem inForcing (ht : t ∈ moveTests) : t ∈ standard requests :=
  inRequests (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))

theorem inNames {c : Clause} (hc : c ∈ tests.clauses) : c.test ∈ standard requests :=
  inRequests (List.mem_append_right _ (List.mem_map_of_mem (f := Clause.test) hc))

theorem nameClause {c : Clause} (hc : c ∈ tests.clauses) :
    Deduction context (c.test.statement.weakenFree Kind.num) 5961 108 :=
  test (inNames hc)

open private Q5Bounds.Frontend.lifts Q5Bounds.Frontend.Proof.reopen
  Q5Bounds.Frontend.Proof.reopen_cost from Q5Bounds.Q5.Lower.Frontend.Instantiate

variable {U : Ctx} {s : Kind}

/-- The graph parameters retain their values under the input binder. -/
def plug : {U : Ctx} → Actual U inputScope → Actual (U ++ names) inputScope
  | [], _ => fun j => .fvar (.there j)
  | _ :: _, σ => fun j => match j with
    | .here => σ .here
    | .there k => plug (fun i => σ (.there i)) k

theorem plug_before (σ : Actual U inputScope) (i : Variable U s) :
    plug σ (before names i) = σ i := by
  induction i with
  | here => rfl
  | there i ih => exact ih (fun k => σ (.there k))

theorem plug_after (σ : Actual U inputScope) (i : Variable names s) :
    plug σ (after U i) = .fvar (.there i) := by
  induction U with
  | nil => rfl
  | cons u U ih => exact ih (fun k => σ (.there k))

private theorem restore (Γ : Assumptions names) (σ : Actual U inputScope) :
    (Q5Bounds.Frontend.lifts Γ U).map (fun a => a.substituteFree (plug σ)) = liftHyps .num Γ := by
  induction U with
  | nil =>
    apply congrArg (fun f => List.map f Γ)
    funext a
    exact Formula.substituteMapped_of_renaming (VariableRenaming.weaken Kind.num) a
  | cons s U ih =>
    simp only [Q5Bounds.Frontend.lifts,liftHyps,List.map_map]
    refine Eq.trans ?_ (ih (fun i => σ (.there i)))
    apply congrArg (fun f => List.map f (Q5Bounds.Frontend.lifts Γ U))
    funext a
    change (a.weakenFree s).substituteFree (plug σ) = _
    rw [show a.weakenFree s = inst a (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
      from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm,inst_subst]
    rfl

private theorem statementRank {ts : List Test} (ht : t ∈ ts) :
    formulaRank t.statement ≤ formulaRank (bundle ts) := by
  induction ts with
  | nil => cases ht
  | cons a ts ih =>
    rw [bundle,formulaRank]
    rcases List.mem_cons.mp ht with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem testRank {ts : List Test} (cost : formulaRank (bundle ts) + 1 ≤ 5960)
    (ht : t ∈ ts) : formulaRank t.statement + 1 ≤ 5960 :=
  (Nat.succ_le_succ (statementRank ht)).trans cost

theorem specialise (P : Form (U ++ names)) (σ : Actual U inputScope)
    (ht : t ∈ standard requests) (eq : t.statement = quantify names U P) :
    Deduction context (P.substituteFree (plug σ)) 5961 (108 + 2 * U.length) := by
  obtain ⟨d,r,h⟩ := project ⟨t,ht,eq⟩
  have rank := testRank bundleRank ht
  rw [eq,quantify_rank] at rank
  have lifted : Deduction (liftHyps .num (assumptions (standard requests)))
      (P.substituteFree (plug σ)) 5961 (106 + 2 * U.length) := by
    rw [← restore _ σ]
    obtain ⟨hd,rd⟩ := Q5Bounds.Frontend.Proof.reopen_cost U P d
    refine ⟨.subst _ (Q5Bounds.Frontend.Proof.reopen U P d),rd.trans (max_le r (rank.trans (by decide))),?_⟩
    rw [Proof.height,hd]
    omega
  have step := (lifted.weaken (Uniform.guard.instantiateTop Uniform.input)).weaken
    (Uniform.noRejection (Uniform.table MatrixEval.reject))
  exact step.enlarge le_rfl (by omega)

open private Q5Bounds.Frontend.paired Q5Bounds.Frontend.paired_at
  from Q5Bounds.Q5.Lower.Frontend.Transfer
open GraphEntry (slots atSlot)

abbrev key : Cls inputScope := GraphSetup.graph.weakenFree Kind.num

private theorem gates {G : Ctx} {P : Form G} {α : Type} {r h k d : Nat}
    (is : List α) (gate : α → Gate G) (σ : Actual G inputScope)
    (a : Deduction context ((guardList (is.map gate) P).substituteFree σ) k d)
    (facts : ∀ i, Deduction context ((gate i).test.substituteFree σ) r h) :
    Deduction context (P.substituteFree σ) (max k r) (max d h + is.length) := by
  induction is generalizing k d with
  | nil => exact a.enlarge (le_max_left ..) (le_max_left ..)
  | cons i is ih =>
    have step := Deduction.mp (p := (gate i).test.substituteFree σ)
      (q := (guardList (is.map gate) P).substituteFree σ) a (facts i)
    exact (ih step).enlarge (by omega) (by rw [List.length_cons]; omega)

private theorem leftEq (ρ η : Actual U inputScope) :
    Eq (α := Actual U inputScope) (fun i => (GraphKit.source U i).substituteMapped
      VariableSubstitution.boundId (plug (Q5Bounds.Frontend.paired ρ η))) ρ := by
  funext s i
  change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot false i)) = _
  rw [plug_before,Q5Bounds.Frontend.paired_at]
  rfl

private theorem rightEq (ρ η : Actual U inputScope)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (closed : ∀ _ : Variable U .cls, False) :
    Eq (α := Actual U inputScope) (fun i => (GraphKit.target U i).substituteMapped
      VariableSubstitution.boundId (plug (Q5Bounds.Frontend.paired ρ η))) η := by
  funext s i
  cases s with
  | cls => exact (closed i).elim
  | num =>
    change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot false i)) = _
    rw [plug_before,Q5Bounds.Frontend.paired_at]
    exact same i
  | raw =>
    change plug (Q5Bounds.Frontend.paired ρ η) (before names (atSlot true i)) = _
    rw [plug_before,Q5Bounds.Frontend.paired_at]
    rfl

private def arcGate (i : Variable U .raw) :=
  GraphKit.Gate.link (label (slots U)) (GraphKit.source U i) (GraphKit.target U i)

private theorem gateEq (ρ η : Actual U inputScope) (i : Variable U .raw) :
    (arcGate i).test.substituteFree (plug (Q5Bounds.Frontend.paired ρ η)) = edge key (ρ i) (η i) := by
  let σ : Actual (slots U) inputScope := Q5Bounds.Frontend.paired ρ η
  change edge (plug σ (GraphKit.after (slots U) (F := names) .here))
    (plug σ (before names (atSlot false i))) (plug σ (before names (atSlot true i))) = _
  rw [plug_after,plug_before,plug_before]
  unfold σ
  rw [Q5Bounds.Frontend.paired_at,Q5Bounds.Frontend.paired_at]
  rfl

variable {r h : Nat}

/-- Transfer a formula on the actual argument terms. Each free raw
variable costs one graph application, even when two values coincide. -/
theorem moveAt {P : Form U} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.move P closed ∈ standard requests) (ρ η : Actual U inputScope)
    (same : ∀ i : Variable U .num, ρ i = η i)
    (edges : ∀ i : Variable U .raw, Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst P ρ).iff (inst P η)) (max 5961 r)
      (max (108 + 2 * (slots U).length) h + (indices U).length) := by
  let σ : Actual (slots U) inputScope := Q5Bounds.Frontend.paired ρ η
  have all := specialise (GraphKit.transfer P (label (slots U)) (GraphKit.source U) (GraphKit.target U)) σ ht rfl
  have result := gates (P := (inst P (GraphKit.source U)).iff (inst P (GraphKit.target U)))
    (indices U) arcGate (plug σ) all (r := r) (h := h)
    (fun i => (gateEq ρ η i).symm ▸ edges i)
  change Deduction context (((inst P (GraphKit.source U)).substituteFree (plug σ)).iff
    ((inst P (GraphKit.target U)).substituteFree (plug σ))) _ _ at result
  rw [inst_subst,inst_subst,leftEq ρ η,rightEq ρ η same closed] at result
  exact result

open private Q5Bounds.Q5.Lower.GraphKit.onlyRaw Q5Bounds.Q5.Lower.GraphKit.lengths
  from Q5Bounds.Q5.Lower.GraphRank

/-- Ambient formulas have exactly one graph guard per argument. -/
theorem ambientAt {n : Nat} (P : HF.Formula n) (ht : ambientTest P ∈ standard requests)
    (ρ η : Actual (ScopeTransfer.slots n) inputScope)
    (edges : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst (ambientPattern P) ρ).iff (inst (ambientPattern P) η))
      (max 5961 r) (max (108 + 4*n) h + n) := by
  have a := moveAt (P := ambientPattern P)
    (closed := fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v)) ht ρ η
    (fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) edges
  obtain ⟨guards,slots⟩ := Q5Bounds.Q5.Lower.GraphKit.lengths n
  refine a.enlarge le_rfl ?_
  rw [guards,slots]
  omega

abbrev start : Raw inputScope := GraphSetup.critical.weakenFree Kind.num
abbrev image : Raw inputScope := GraphSetup.image.weakenFree Kind.num

private theorem first {Γ : Assumptions names} (a : Deduction Γ GraphKit.initial 5961 105) :
    Deduction Γ (edge GraphSetup.graph GraphSetup.critical GraphSetup.image) 5961 109 :=
  a.left.left.left.left.enlarge (by decide) le_rfl

theorem startEdge : Deduction context (edge key start image) 5961 112 :=
  enter (first (startFacts bundleRank count))

def oneArg (x : Raw inputScope) : Actual [.raw] inputScope :=
  VariableSubstitution.cons x VariableSubstitution.empty

theorem unaryAt (P : HF.Formula 1) (ht : ambientTest P ∈ standard requests)
    {x y : Raw inputScope} (d : Deduction context (edge key x y) 5961 112) :
    Deduction context ((inst (ambientPattern P) (oneArg x)).iff
      (inst (ambientPattern P) (oneArg y))) 5961 113 := by
  apply ambientAt P ht (oneArg x) (oneArg y) (r := 5961) (h := 112)
  intro i
  cases i with
  | here => exact d
  | there i => cases i

/-- The first displayed edge transports the limit-stage assertion. -/
theorem limitAtStart :
    Deduction context ((inst (ambientPattern Orders.limitStage) (oneArg start)).iff
      (inst (ambientPattern Orders.limitStage) (oneArg image))) 5961 113 :=
  unaryAt _ (inLift (.head _)) startEdge

/-- Numeral names are fixed for all terms of the opened input language. -/
theorem numeralEdge (n : Expr inputScope .num) :
    Deduction context (edge key (nu n) (nu n)) 5961 113 := by
  have b := (initialFacts.right.right.allEBound n)
  have f := initialFacts.left.right.right.allEBound (nu n)
  exact (Deduction.mp (p := below (nu n) start) (q := edge key (nu n) (nu n)) f b).enlarge
    (by decide) le_rfl

def twoArgs (x y : Raw inputScope) : Actual [.raw,.raw] inputScope :=
  VariableSubstitution.cons x (oneArg y)

theorem binaryAt (P : HF.Formula 2) (ht : ambientTest P ∈ standard requests)
    {x x' y y' : Raw inputScope} (d : Deduction context (edge key x x') r h)
    (e : Deduction context (edge key y y') r h) :
    Deduction context ((inst (ambientPattern P) (twoArgs x y)).iff
      (inst (ambientPattern P) (twoArgs x' y'))) (max 5961 r) (max 116 h + 2) := by
  apply ambientAt P ht (twoArgs x y) (twoArgs x' y') (r := r) (h := h)
  intro i
  cases i with
  | here => exact d
  | there i => cases i with
    | here => exact e
    | there i => cases i

theorem carrierTransfer {x y : Raw inputScope} (d : Deduction context (edge key x y) 5961 113) :
    Deduction context ((inst (ambientPattern (Orders.setF Orders.carrierF)) (twoArgs x start)).iff
      (inst (ambientPattern (Orders.setF Orders.carrierF)) (twoArgs y image))) 5961 118 := by
  have ht : ambientTest (Orders.setF Orders.carrierF) ∈ Orders.tests :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))
  exact binaryAt _ (inOrders ht) d (startEdge.enlarge le_rfl (by decide))

/-- The bounded good-head test permits the actual input as a parameter. -/
theorem goodHeadAtInput :
    Deduction context ((inst (ambientPattern (boundedStage goodHead))
        (twoArgs (nu Uniform.input) start)).iff
      (inst (ambientPattern (boundedStage goodHead))
        (twoArgs (nu Uniform.input) image))) 5961 118 := by
  have h : ambientTest (boundedStage goodHead) ∈ dcGapTests := List.mem_append_right _ (.head _)
  exact binaryAt _ (inLift (.tail _ (List.mem_append_right _ h))) (numeralEdge Uniform.input)
    (startEdge.enlarge le_rfl (by decide))

abbrev cutoff : Raw inputScope := GraphSetup.right.weakenFree Kind.num

private theorem single_plug (ρ : Actual U inputScope) :
    Eq (α := Actual U inputScope) (fun i => (single U i).substituteMapped
      VariableSubstitution.boundId (plug ρ)) ρ := by
  funext _ i
  exact plug_before ρ i

private theorem lift_plug (ρ : Actual U inputScope) :
    Eq (α := Actual (.raw :: U) (.raw :: inputScope))
      (fun i => (VariableSubstitution.liftFree Kind.raw (single U) i).substituteMapped
        VariableSubstitution.boundId (VariableSubstitution.liftFree Kind.raw (plug ρ)))
      (VariableSubstitution.liftFree Kind.raw ρ) := by
  funext s i
  cases i with
  | here => rfl
  | there i =>
    exact congrArg (fun t => Term.weakenFree Kind.raw t) (plug_before ρ i)

private theorem law_plug (P : Form (.raw :: U)) (ρ : Actual U inputScope) :
    (graphLaw (cutAt U) P (single U)).substituteFree (plug ρ) =
      graphLaw cutoff P ρ := by
  change ((existence P (single U)).substituteFree (plug ρ)).imp
    (inst (bounded (cutAt U) (pullNext P (single U))) (plug ρ)) = _
  unfold existence bounded
  rw [inst_subst,single_plug,subst_exists _ (plug ρ)]
  let c := GraphKit.after U (F := names) (.there (.there .here))
  change (existence P ρ).imp (((below (.fvar .here)
    ((plug ρ c).weakenFree Kind.raw)).conj
    ((pullNext P (single U)).substituteFree
      (VariableSubstitution.liftFree Kind.raw (plug ρ)))).existsFreeTop Kind.raw) = _
  unfold c pullNext
  rw [plug_after,inst_subst,lift_plug]
  rfl

private def markAt (i : Variable U .raw) := Gate.mark (single U i) (cutAt U)

private theorem mark_plug (ρ : Actual U inputScope) (i : Variable U .raw) :
    (markAt i).test.substituteFree (plug ρ) = below (ρ i) cutoff := by
  change below (plug ρ (GraphKit.before names i))
    (plug ρ (GraphKit.after U (F := names) (.there (.there .here)))) = _
  rw [plug_before,plug_after]
  rfl

/-- Reflection uses one smallness proof per raw parameter. The conclusion
keeps the witness and its cutoff receipt under one existential. -/
theorem reflectAt {P : Form (.raw :: U)} {closed : ∀ _ : Variable U .cls, False}
    (ht : Test.reflect P closed ∈ standard requests) (ρ : Actual U inputScope)
    (small : ∀ i : Variable U .raw, Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff P ρ) (max 5961 r)
      (max (108 + 2 * U.length) h + (indices U).length) := by
  have all := specialise (GraphKit.reflect P (cutAt U) (single U)) ρ ht rfl
  rw [← law_plug]
  exact gates (P := graphLaw (cutAt U) P (single U))
    (indices U) markAt (plug ρ) all (r := r) (h := h)
    (fun i => (mark_plug ρ i).symm ▸ small i)

/-- A registered name-transfer clause can be used without indexing
through the list of the other tests. -/
theorem moveName {n : Nat} {P : HF.Formula n} (hc : Clause.move P ∈ tests.clauses)
    (ρ η : Actual (ScopeTransfer.slots n) inputScope)
    (edges : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (edge key (ρ i) (η i)) r h) :
    Deduction context ((inst (ambientPattern P) ρ).iff (inst (ambientPattern P) η))
      (max 5961 r) (max (108 + 4*n) h + n) :=
  ambientAt P (inNames hc) ρ η edges

theorem reflectFailure {n : Nat} (P : HF.Formula (n+1))
    (ht : failureTest P ∈ standard requests) (ρ : Actual (ScopeTransfer.slots n) inputScope)
    (small : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample P) ρ)
      (max 5961 r) (max (108 + 2*n) h + n) := by
  have slots : ∀ m, (ScopeTransfer.slots m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [ScopeTransfer.slots,List.length_cons,ih]
  have t := reflectAt (P := counterexample P)
    (closed := fun i => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw i)) ht ρ small
  refine t.enlarge le_rfl ?_
  rw [slots,(Q5Bounds.Q5.Lower.GraphKit.lengths n).1]

theorem reflectName {n : Nat} {P : HF.Formula (n+1)} (hc : Clause.reflect P ∈ tests.clauses)
    (ρ : Actual (ScopeTransfer.slots n) inputScope)
    (small : ∀ i : Variable (ScopeTransfer.slots n) .raw,
      Deduction context (below (ρ i) cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample (.imp P .bot)) ρ)
      (max 5961 r) (max (108 + 2*n) h + n) :=
  reflectFailure _ (inNames hc) ρ small

theorem imageBelow : Deduction context (below image cutoff) 5961 113 :=
  initialFacts.left.left.right.right.left.enlarge (by decide) le_rfl

/-- Specialize the second witness test for the two names in a failed
choice rule. The right cutoff bounds the reflected witness. -/
theorem containerAt {x : Raw inputScope} (small : Deduction context (below x cutoff) r h) :
    Deduction context (graphLaw cutoff (counterexample (.imp container .bot)) (oneArg x))
      (max 5961 r) (max 110 h + 1) := by
  have ht : failureTest (.imp container .bot) ∈ liftTests :=
    .tail _ (List.mem_append_left _ (.tail _ (.head _)))
  apply reflectFailure _ (inLift ht) (oneArg x) (r := r) (h := h)
  intro i
  cases i with
  | here => exact small
  | there i => cases i

theorem containerAtImage :
    Deduction context (graphLaw cutoff (counterexample (.imp container .bot)) (oneArg image))
      5961 114 :=
  containerAt imageBelow

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
