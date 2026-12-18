import Q5Bounds.Q5.Lower.NestedLaw
import Q5Bounds.Q5.Lower.RawAtoms

/-! # Finite compilation of scoped deductions

Each declaration gives the child its universally quantified guarded
membership law. Pull uses a registered template as an upper bound on
the rank of the predicate. There is no unbounded graph splitting rule.
-/

namespace Q5Bounds.Q5.Lower.ScopedFinite

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source

def coverage {F : Ctx} (D : Desc F) (rs : List (BinaryDesc F)) : Nat :=
  max (formulaRank D) ((rs.map formulaRank).sum)

private theorem covered {F : Ctx} (D : Desc F) (rs : List (BinaryDesc F)) :
    ∀ b ∈ rs, formulaRank b ≤ coverage D rs := by
  intro b h
  apply le_trans _ (Nat.le_max_right ..)
  clear D
  induction rs with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

inductive Proof : {F : Ctx} → Book F → Assumptions F → Form F → Type where
  | kernel {F K Γ p} (d : HilbertDerivation RawKernel.Core F p) : Proof K Γ p
  | hypothesis {F K Γ} {p : Form F} (n : Nat) (h : Γ[n]? = some p) : Proof K Γ p
  | andI {F K Γ} {p q : Form F} (left : Proof K Γ p) (right : Proof K Γ q) :
      Proof K Γ (.conj p q)
  | andL {F K Γ} {p q : Form F} (d : Proof K Γ (.conj p q)) : Proof K Γ p
  | andR {F K Γ} {p q : Form F} (d : Proof K Γ (.conj p q)) : Proof K Γ q
  | iffI {F K Γ} {p q : Form F} (left : Proof K Γ (.imp p q))
      (right : Proof K Γ (.imp q p)) : Proof K Γ (.iff p q)
  | iffL {F K Γ} {p q : Form F} (d : Proof K Γ (.iff p q)) : Proof K Γ (.imp p q)
  | iffR {F K Γ} {p q : Form F} (d : Proof K Γ (.iff p q)) : Proof K Γ (.imp q p)
  | impI {F K Γ} {p q : Form F} (d : Proof K (p::Γ) q) : Proof K Γ (.imp p q)
  | impE {F K Γ} {p q : Form F} (f : Proof K Γ (.imp p q)) (a : Proof K Γ p) : Proof K Γ q
  | allI {F s} {K : Book F} {Γ p}
      (d : Proof (liftBook s K) (liftHyps s Γ) p) : Proof K Γ (p.forallFreeTop s)
  | allE {F s} {K : Book F} {Γ} {p : Form (s::F)}
      (d : Proof K Γ (p.forallFreeTop s)) (x : Expr F s) : Proof K Γ (p.instantiateFreeTop x)
  | existsI {F s} {K : Book F} {Γ} {p : Form (s::F)}
      (x : Expr F s) (d : Proof K Γ (p.instantiateFreeTop x)) : Proof K Γ (p.existsFreeTop s)
  | existsE {F s} {K : Book F} {Γ q} {p : Form (s::F)}
      (d : Proof K Γ (p.existsFreeTop s))
      (body : Proof (liftBook s K) (p :: liftHyps s Γ) (q.weakenFree s)) : Proof K Γ q
  | small {F} {K : Book F} {Γ x c} (h : Record.small x c ∈ K) : Proof K Γ (below x c)
  | nuMembers {F} {K : Book F} {Γ} (x : Raw F) (n : Expr F .num) :
      Proof K Γ (.iff (member x (nu n)) (numeralMembers x n))
  | nuInjective {F} {K : Book F} {Γ} (m n : Expr F .num) :
      Proof K Γ (.iff (.equal (nu m) (nu n)) (.equal m n))
  | withNuSmall {F} {K : Book F} {Γ q c} (cut : ActiveCut K c) (n : Expr F .num)
      (body : Proof (.small (nu n) c :: K) Γ q) : Proof K Γ q
  | outer {F} {K : Book F} {Γ q} (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F))
      (body : Proof (.outer (.fvar .here) :: declare K a D rs) (law D :: liftHyps .raw Γ) (q.weakenFree Kind.raw)) :
      Proof K Γ q
  /-- At birth install the restriction procedure, whose subject and class
  are supplied at later specialisations of the second hypothesis. -/
  | nested {F} {K : Book F} {Γ q} (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F))
      (P : Desc (.cls::.raw::.raw::F))
      (body : Proof (.outer (.fvar .here) :: declare K a D rs)
        (law D :: restriction (.fvar .here) P :: liftHyps .raw Γ) (q.weakenFree Kind.raw)) :
      Proof K Γ q
  /-- A proved smallness comparison is available as a scope mark in the child.
  Operations requiring a declaration check that requirement at their own use site. -/
  | remember {F} {K : Book F} {Γ x c q} (given : below x c ∈ Γ)
      (child : Proof (.small x c :: K) Γ q) : Proof K Γ q
  /-- Membership in a raw name carries the strict bound of that name. -/
  | rawSmall {F} {K : Book F} {Γ} (u a : Raw F) :
      Proof K Γ ((member u a).imp (below u a))
  | belowTrans {F} {K : Book F} {Γ} (u a c : Raw F) :
      Proof K Γ ((below u a).imp ((below a c).imp (below u c)))
  | pull {F U} {K : Book F} {Γ c B} (outer : Record.outer c ∈ K)
      (reg : Record.registered c B ∈ K) (p : Form (.raw::U)) (ρ : Actual U F)
      (anchor : Anchored K c ρ) (le : formulaRank p ≤ formulaRank B) : Proof K Γ (pullFormula c p ρ)
  | collect {F} {K : Book F} {Γ c B} (outer : Record.outer c ∈ K)
      (reg : Record.registered c B ∈ K) (u : Raw F) : Proof K Γ (collectSequent c B u)

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {p : Form F}

def cost {F : Ctx} {K : Book F} {Γ : Assumptions F} {p : Form F} : Proof K Γ p → Nat
  | .kernel d => RawKernel.cost d
  | .hypothesis .. => 0
  | @Proof.andI _ _ _ p q l r => formulaRank (p.conj q) + cost l + cost r + 6
  | @Proof.andL _ _ _ p q h => formulaRank (p.conj q) + cost h + 3
  | @Proof.andR _ _ _ p q h => formulaRank (p.conj q) + cost h + 3
  | @Proof.iffI _ _ _ p q l r => formulaRank ((p.imp q).conj (q.imp p)) + cost l + cost r + 6
  | @Proof.iffL _ _ _ p q h => formulaRank ((p.imp q).conj (q.imp p)) + cost h + 3
  | @Proof.iffR _ _ _ p q h => formulaRank ((p.imp q).conj (q.imp p)) + cost h + 3
  | @Proof.impI _ _ _ p q h => formulaRank (p.imp q) + cost h + 3
  | @Proof.impE _ _ _ p q f a => formulaRank (p.imp q) + cost f + cost a + 6
  | @Proof.allI _ _ _ _ a h => formulaRank a.abstractFreeTop + cost h + 3
  | @Proof.allE _ _ _ _ a h _ => formulaRank a.abstractFreeTop + cost h + 3
  | @Proof.existsI _ _ _ _ a _ h => formulaRank a.abstractFreeTop + cost h + 3
  | @Proof.existsE _ s _ _ _ a l r => max (sortRank s) (formulaRank a.abstractFreeTop) + cost l + cost r + 3
  | .small .. => 0
  | .nuMembers .. | .nuInjective .. => 9
  | .withNuSmall _ _ d | .remember _ d => cost d
  | .outer _ D rs h => coverage D rs + cutCost 27 (cost h) + 8
  | .nested _ D rs P h => nestCost D rs P (cost h)
  | .rawSmall .. => 3
  | .belowTrans .. => 6
  | @Proof.pull _ _ _ _ c _ _ _ a ρ _ _ => formulaRank (pullFormula c a ρ) + 3
  | @Proof.collect _ _ _ c B _ _ u => formulaRank (collectSequent c B u) + 3

private theorem raise {m V d e : Nat} {op : Op} (h : Scoped K Γ p m V d op) (le : d ≤ e) :
    Scoped K Γ p m V e op := by
  intro x s E vs keep live paid
  exact h x s E vs keep live (paid.shorten le)

set_option maxHeartbeats 1000000 in
theorem compile (D : Proof K Γ p) :
    ∃ op, ∀ m V d, cost D ≤ V → cost D ≤ d → Scoped K Γ p m V d op := by
  induction D with
  | @kernel F K Γ p d =>
    rw [cost]
    exact RawKernel.inContext d K Γ
  | @hypothesis F K Γ p n hit =>
    exact ⟨.call 0 [n+1],fun _ _ _ _ _ => raise (hypothesis hit) (Nat.zero_le _)⟩
  | @andI F K Γ p q l r ih jh =>
    obtain ⟨o,h⟩ := ih
    obtain ⟨i,g⟩ := jh
    refine ⟨twoCuts Γ.length o i (.shuffle [1,0] 2 (.join (.call 1 [0]))),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (pairIn (by omega) (h m V (cost l) (by omega) le_rfl) (g m V (cost r) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @andL F K Γ p q l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨bindCode (Γ.length+1) (skip o) (.fields (.call 2 [0])),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise ((pairOut (by omega) (h m V (cost l) (by omega) le_rfl)).1)
      (by unfold cutCost; omega)
  | @andR F K Γ p q l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨bindCode (Γ.length+1) (skip o) (.fields (.call 2 [1])),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise ((pairOut (by omega) (h m V (cost l) (by omega) le_rfl)).2)
      (by unfold cutCost; omega)
  | @iffI F K Γ p q l r ih jh =>
    obtain ⟨o,h⟩ := ih
    obtain ⟨i,g⟩ := jh
    refine ⟨twoCuts Γ.length o i (.shuffle [1,0] 2 (.join (.call 1 [0]))),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (iffPair.mpr (pairIn (by omega) (h m V (cost l) (by omega) le_rfl) (g m V (cost r) (by omega) le_rfl)))
      (by unfold cutCost; omega)
  | @iffL F K Γ p q l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨bindCode (Γ.length+1) (skip o) (.fields (.call 2 [0])),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise ((pairOut (by omega) (iffPair.mp (h m V (cost l) (by omega) le_rfl))).1)
      (by unfold cutCost; omega)
  | @iffR F K Γ p q l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨bindCode (Γ.length+1) (skip o) (.fields (.call 2 [1])),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise ((pairOut (by omega) (iffPair.mp (h m V (cost l) (by omega) le_rfl))).2)
      (by unfold cutCost; omega)
  | @impI F K Γ p q l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨lambda Γ.length o,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    rw [← show (stack m Γ).length = Γ.length from List.length_map _]
    exact raise (arrowIn (by omega) (h m V (cost l) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @impE F K Γ p q l r ih jh =>
    obtain ⟨o,h⟩ := ih
    obtain ⟨i,g⟩ := jh
    refine ⟨twoCuts Γ.length o i (.call 1 [0,2]),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (arrowOut (by omega) (h m V (cost l) (by omega) le_rfl) (g m V (cost r) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @allI F s K Γ a l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨.alloc (.shuffle [0] 2 o) (List.range (Γ.length+1)) (.call 1 [0]),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (universalIn (by omega) (h m V (cost l) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @allE F s K Γ a l x ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨.alloc (.call 0 [1]) (List.range (Γ.length+1)) (skip o),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (universalOut (by omega) (h m V (cost l) (by omega) le_rfl) x (valueTerm_all x))
      (by unfold cutCost; omega)
  | @existsI F s K Γ a x l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨.alloc (.wrap (.call 1 [0])) (List.range (Γ.length+1)) (skip o),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (witnessIn (a := a) (by omega) x (valueTerm_all x) (h m V (cost l) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @existsE F s K Γ q a l r ih jh =>
    obtain ⟨o,h⟩ := ih
    obtain ⟨i,g⟩ := jh
    refine ⟨.alloc (.openWitness (.shuffle [1,0] 2 i)) (List.range (Γ.length+1)) (skip o),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (witnessOut (by omega) (h m V (cost l) (by omega) le_rfl) (g m V (cost r) (by omega) le_rfl))
      (by unfold cutCost; omega)
  | @small F K Γ x c hit =>
    refine ⟨.mark (.call 1 [0]),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.small x c hit)
      (by omega)
  | @nuMembers F K Γ x n =>
    refine ⟨RawAtoms.membersCode Γ.length,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.nuMembers x n (by omega))
      (by omega)
  | @nuInjective F K Γ x n =>
    refine ⟨RawAtoms.injectiveCode Γ.length,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.nuInjective x n (by omega))
      (by omega)
  | @withNuSmall F K Γ q c hit n l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨o,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.withNuSmall hit n (h m V (cost l) (by omega) le_rfl))
      (by omega)
  | @remember F K Γ x c q hit l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨.shuffle [] 0 o,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.remember hit (h m V (cost l) (by omega) le_rfl))
      (by omega)
  | @outer F K Γ q a D rs l ih =>
    obtain ⟨o,h⟩ := ih
    refine ⟨.declare (cutLawCode Γ.length o),?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (outerLaw (R := coverage D rs) (valueTerm_all a) D rs (by omega) (Nat.le_max_left ..) (covered D rs) (h m V (cost l) (by unfold cutCost at wide; omega) le_rfl))
      (by omega)
  | @nested F K Γ q a D rs P l ih =>
    rw [cost]
    exact compileNested a D rs P (cost l) ih
  | @rawSmall F K Γ u a =>
    refine ⟨RawAtoms.projectCode Γ.length,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.rawSmall u a (by omega))
      (by omega)
  | @belowTrans F K Γ u a c =>
    refine ⟨RawAtoms.transCode Γ.length,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    exact raise (RawAtoms.belowTrans u a c (by omega))
      (by omega)
  | @collect F K Γ c B active reg u =>
    refine ⟨lambda Γ.length collectCode,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    rw [← show (stack m Γ).length = Γ.length from List.length_map _]
    exact raise (collectOpen active reg (valueTerm_all c) (valueTerm_all u) (by omega))
      (by omega)
  | @pull F U K Γ c B active reg p ρ a le =>
    refine ⟨lambda Γ.length pullCode,?_⟩
    intro m V d wide fuel
    rw [cost] at wide fuel
    rw [← show (stack m Γ).length = Γ.length from List.length_map _]
    exact raise (pullOpen active reg (valueTerm_all c) p ρ (fun _ => valueTerm_all _) a le (by omega))
      (by omega)

/-- The declaration hypothesis can be applied to a term chosen after the
allocation. This is an ordinary instance of Hilbert specialisation. -/
def Proof.descriptor {K : Book (.raw::F)} {Γ : Assumptions (.raw::F)}
    {D : Desc F} (h : Proof K Γ (law D)) (u : Raw (.raw::F)) :
    Proof K Γ (.iff (member u (.fvar .here)) (.conj (below u (.fvar .here))
      ((D.weakenFree Kind.raw).instantiateTop u))) :=
  let ax := @HilbertBaseAxiom.forall_specialization language (.raw::F) Kind.raw (point D) u
  .impE (.kernel (.logical_axiom ax)) h

end Q5Bounds.Q5.Lower.ScopedFinite
