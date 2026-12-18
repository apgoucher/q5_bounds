import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Core
import Q5Bounds.Q5.Lower.ReserveLogicStructural
import Q5Bounds.Q5.Lower.ReserveClass

/-! # Quantitative Hilbert compilation in the intermediate language

Each logical axiom instance uses at most 24 points, independently of
the table order. For a proof the maximum type rank and the cost of the
longest proof branch can be read from its syntax before choosing a table.
-/

namespace Q5Bounds.Q5.Lower.RawKernel

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source
open MoveEntryOwner (Tuple)
open private LaverWA0.MoveLive.Source.negFalse from Q5Bounds.Compiler.Logic

variable {F : Ctx} {p : Form F} {V m : Nat}

def Leaf (p : Form F) : Prop := ∃ (d : Nat) (op : Op), d ≤ 24 ∧
  ∀ m V, formulaRank p ≤ V → Scoped [] [] p m V d op

private theorem fact (h : ∀ (m : Nat) (x : Tuple m F), Positive (read p (empty m) x)) :
    Scoped [] [] p m V 0 returnFact := by
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  refine Checked.grant (h m x) ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

private theorem falsity (p : Form F) : Leaf (.imp .falsum p) := by
  refine ⟨3,lambda 0 (.challenge 1),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 0) wide
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,absurd,_⟩ := g.uncons
  exact Checked.challenge rfl absurd (LaverWA0.MoveLive.Source.negFalse x)

private theorem contra (p q : Form F) : Leaf (p.imp (p.neg.imp q)) := by
  refine ⟨6,lambda 0 (lambda 1 (.call 1 [2])),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 3) wide
  apply arrowIn (L := 0) (by rw [formulaRank] at wide; omega)
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,neg,h⟩ := g.uncons
  obtain ⟨_,_,rfl,val,_⟩ := h.uncons
  exact Checked.call rfl rfl neg (.ret val)

private theorem exContradiction (p q : Form F) : Leaf (p.neg.imp (p.imp q)) := by
  refine ⟨6,lambda 0 (lambda 1 (.call 2 [1])),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 3) wide
  apply arrowIn (L := 0) (by rw [formulaRank] at wide; omega)
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,_,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,val,h⟩ := g.uncons
  obtain ⟨_,_,rfl,neg,_⟩ := h.uncons
  exact Checked.call rfl rfl neg (.ret val)

private theorem deny (p : Form F) : Leaf ((p.imp .falsum).imp p.neg) := by
  refine ⟨6,lambda 0 (.alloc (skip (.grant (.call 2 [1,0]))) (List.range 2) (.call 1 [0])),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 3) wide
  have rank : formulaRank p + 1 ≤ V := by simp only [formulaRank] at wide; omega
  apply Q5Bounds.Q5.Lower.negI (L := 0) (S := atForm m p) (Γ := [atForm m (p.imp .falsum)]) rank
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,v,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,f,_⟩ := g.uncons
  refine Checked.grant (positive_kont.mpr (LaverWA0.MoveLive.Source.negFalse x)) ?_
  intro G _ old caller
  exact Checked.call rfl rfl (old _ _ _ f) (.imp (old _ _ _ v) caller)

private theorem peirce (p : Form F) : Leaf ((p.neg.imp p).imp p) := by
  refine ⟨3,lambda 0 (.call 1 [0,0]),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 0) wide
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,k,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,f,_⟩ := g.uncons
  exact Checked.call rfl rfl f (.imp k k)

private theorem splitCases (p q : Form F) :
    Leaf ((p.imp q).imp ((p.neg.imp q).imp q)) := by
  refine ⟨9,lambda 0 (lambda 1 (.alloc (.call 3 [0,1]) (List.range 3) (.call 2 [0,1]))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 6) wide
  apply arrowIn (L := 3) (by rw [formulaRank] at wide; omega)
  have bound : formulaRank p + 1 ≤ V := by simp only [formulaRank] at wide; omega
  refine Q5Bounds.Q5.Lower.saveBody (S := (atForm m p).kont) (L := 0) (R := 0)
    (Γ := [(atForm m q).kont, atForm m (p.neg.imp q), atForm m (p.imp q)]) bound
    (fun _ => trivial) ?_ ?_
  · intro x s E vs _ _ _ _ frame args input
    obtain ⟨_,_,rfl,k,g⟩ := frame.uncons
    obtain ⟨_,_,rfl,_,h⟩ := g.uncons
    obtain ⟨_,_,rfl,f,_⟩ := h.uncons
    change Supply E s (.kont _) args at input
    cases input with
    | ret a => exact Checked.call rfl rfl f (.imp a k)
  · intro x s E vs _ _ _ _ frame
    obtain ⟨_,_,rfl,esc,g⟩ := frame.uncons
    obtain ⟨_,_,rfl,k,h⟩ := g.uncons
    obtain ⟨_,_,rfl,fn,_⟩ := h.uncons
    exact Checked.call rfl rfl fn (.imp esc k)

private theorem left (p q : Form F) : Leaf (p.imp (p.disj q)) := by
  refine ⟨3,lambda 0 (.shuffle [1,0] 2 (.inl (.call 1 [0]))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 0) wide
  intro x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.inl (T := (atForm m q).run x) value ?_)
  intro G _ old choice
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret choice)

private theorem right (p q : Form F) : Leaf (q.imp (p.disj q)) := by
  refine ⟨3,lambda 0 (.shuffle [1,0] 2 (.inr (.call 1 [0]))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 0) wide
  intro x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.inr (S := (atForm m p).run x) value ?_)
  intro G _ old choice
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret choice)

private theorem splitSum (p q r : Form F) :
    Leaf ((p.imp r).imp ((q.imp r).imp ((p.disj q).imp r))) := by
  refine ⟨9,lambda 0 (lambda 1 (lambda 2
    (.shuffle [1,0] 2 (.cases (.call 3 [0,1]) (.call 2 [0,1]))))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 6) wide
  apply arrowIn (L := 3) (by rw [formulaRank] at wide; omega)
  apply arrowIn (L := 0) (by simp only [formulaRank] at wide ⊢; omega)
  intro x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,t⟩ := frame.uncons
  obtain ⟨v,_,rfl,choice,t⟩ := t.uncons
  obtain ⟨_,_,rfl,right,t⟩ := t.uncons
  obtain ⟨_,_,rfl,left,_⟩ := t.uncons
  refine Checked.shuffle (ys := [v,k]) rfl (Checked.cases choice ?_ ?_)
  · intro G _ old _ value
    exact Checked.call rfl rfl (old _ _ _ left) (.imp value (old _ _ _ caller))
  · intro G _ old _ value
    exact Checked.call rfl rfl (old _ _ _ right) (.imp value (old _ _ _ caller))

private def ap (n : Nat) (f a : Op) := twoCuts n f a (.call 1 [0,2])

private theorem distribute (p q r : Form F) :
    Leaf ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))) := by
  refine ⟨21,lambda 0 (lambda 1 (lambda 2
    (ap 3 (ap 3 (.call 0 [3]) (.call 0 [1])) (ap 3 (.call 0 [2]) (.call 0 [1]))))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 18) wide
  apply arrowIn (L := 15) (by rw [formulaRank] at wide; omega)
  apply arrowIn (L := 12) (by simp only [formulaRank] at wide ⊢; omega)
  refine arrowOut (p := q) (L := 6) (R := 6) (by simp only [formulaRank] at wide ⊢; omega) ?_ ?_
  · exact arrowOut (p := p) (q := q.imp r) (L := 0) (R := 0)
      (by simp only [formulaRank] at wide ⊢; omega)
      (hypothesis (n := 2) rfl) (hypothesis (n := 0) rfl)
  · exact arrowOut (p := p) (q := q) (L := 0) (R := 0)
      (by simp only [formulaRank] at wide ⊢; omega)
      (hypothesis (n := 1) rfl) (hypothesis (n := 0) rfl)

private theorem weaken (p q : Form F) : Leaf (p.imp (q.imp p)) := by
  refine ⟨6,lambda 0 (lambda 1 (.call 0 [2])),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 3) wide
  apply arrowIn (L := 0) (by rw [formulaRank] at wide; omega)
  exact hypothesis (n := 1) rfl

private theorem introducePair (p q : Form F) :
    Leaf (p.imp (q.imp (p.conj q))) := by
  refine ⟨12,lambda 0 (lambda 1 (twoCuts 2 (.call 0 [2]) (.call 0 [1])
    (.shuffle [1,0] 2 (.join (.call 1 [0]))))),by decide,?_⟩
  intro m V wide
  apply arrowIn (L := 9) wide
  apply arrowIn (L := 6) (by rw [formulaRank] at wide; omega)
  exact pairIn (L := 0) (R := 0) (by simp only [formulaRank] at wide ⊢; omega)
    (hypothesis (n := 1) rfl) (hypothesis (n := 0) rfl)

private theorem eliminatePair (p q : Form F) :
    Leaf ((p.conj q).imp p) ∧ Leaf ((p.conj q).imp q) := by
  constructor
  · refine ⟨6,lambda 0 (bindCode 2 (skip (.call 0 [1])) (.fields (.call 2 [0]))),by decide,?_⟩
    intro m V wide
    apply arrowIn (L := 3) wide
    exact (pairOut (p := p) (q := q) (Γ := [p.conj q]) (L := 0)
      (by rw [formulaRank] at wide; omega) (hypothesis (n := 0) rfl)).1
  · refine ⟨6,lambda 0 (bindCode 2 (skip (.call 0 [1])) (.fields (.call 2 [1]))),by decide,?_⟩
    intro m V wide
    apply arrowIn (L := 3) wide
    exact (pairOut (p := p) (q := q) (Γ := [p.conj q]) (L := 0)
      (by rw [formulaRank] at wide; omega) (hypothesis (n := 0) rfl)).2

theorem logical (a : HilbertBaseAxiom language p) : Leaf p := by
  cases a with
  | implication_distribution p q r => exact distribute p q r
  | self_implication p => exact weaken p p
  | weakening p q => exact weaken p q
  | contradiction p q => exact contra p q
  | classical p => exact peirce p
  | explosion p q => exact exContradiction p q
  | case_analysis p q => exact splitCases p q
  | truth_intro =>
    refine ⟨0,returnFact,by decide,fun _ _ _ => fact ?_⟩
    intro m x
    exact (positive_read (β := empty m) (σ := x) (p := .truth) trivial).mpr trivial
  | falsum_elimination p => exact falsity p
  | negation_intro p => exact deny p
  | negation_elimination p => exact contra p .falsum
  | conjunction_intro p q => exact introducePair p q
  | conjunction_elim_left p q => exact (eliminatePair p q).1
  | conjunction_elim_right p q => exact (eliminatePair p q).2
  | disjunction_intro_left p q => exact left p q
  | disjunction_intro_right p q => exact right p q
  | disjunction_elimination p q r => exact splitSum p q r
  | biconditional_intro p q =>
    obtain ⟨d,op,b,h⟩ := introducePair (p.imp q) (q.imp p)
    exact ⟨d,op,b,fun m V w => h m V w⟩
  | biconditional_elim_left p q =>
    obtain ⟨d,op,b,h⟩ := (eliminatePair (p.imp q) (q.imp p)).1
    exact ⟨d,op,b,fun m V w => h m V w⟩
  | biconditional_elim_right p q =>
    obtain ⟨d,op,b,h⟩ := (eliminatePair (p.imp q) (q.imp p)).2
    exact ⟨d,op,b,fun m V w => h m V w⟩
  | forall_specialization i b t => exact ⟨3,_,by decide,fun _ _ w => allSpec i b t w⟩
  | forall_distribution i l r => exact ⟨18,_,by decide,fun _ _ w => allDist i l r w⟩
  | vacuous_forall i p => exact ⟨6,_,by decide,fun _ _ w => allVac i p w⟩
  | exists_introduction i b t => exact ⟨3,_,by decide,fun _ _ w => someIntro i b t w⟩
  | exists_elimination i b q => exact ⟨15,_,by decide,fun _ _ w => someElim i b q w⟩
  | equality_substitution i l r b => exact ⟨6,_,by decide,fun _ _ w => equalSub i l r b w⟩
  | equality_reflexivity t => exact ⟨0,_,by decide,fun _ _ _ => equalSelf t⟩

abbrev Core := WithComprehension ScopeArithmetic.PA

def leafCost (p : Form F) := 24 + 2 * formulaRank p

private theorem core {a : Sentence language} (ax : Core a) :
    ∃ (d : Nat) (op : Op), d ≤ leafCost a ∧
      ∀ m V, formulaRank a ≤ V → Scoped [] [] a m V d op := by
  cases ax with
  | number h _ =>
    refine ⟨0,returnFact,Nat.zero_le _,fun _ _ _ => fact ?_⟩
    intro m x
    have e : Eq (α := Tuple m []) x (empty m) := by funext _ j; cases j
    rw [e]
    exact pa_positive h
  | @classOf G P =>
    refine ⟨17 + 3 * G.length,_,?_,fun _ _ wide => ClassReserve.comprehensionScoped P wide⟩
    rw [leafCost,ClassReserve.rankComprehension]
    omega

/-- Only ranks of actual conclusions and costs of immediate premises
enter the recurrence. The term chosen for specialisation has no cost here. -/
def cost {F : Ctx} {p : Form F} (h : HilbertDerivation Core F p) : Nat :=
  match h with
  | .logical_axiom _ => leafCost p
  | .theory_axiom (sentence := a) _ => leafCost a
  | .modus_ponens l r => max (cost l) (cost r) + 6
  | .forall_generalization d => max (formulaRank p) (cost d) + 3
  | .free_strengthening d => cost d
  | .free_substitution _ d => cost d

theorem rank_le (h : HilbertDerivation Core F p) : formulaRank p ≤ cost h := by
  induction h with
  | logical_axiom a => rw [cost,leafCost]; omega
  | @theory_axiom F a h =>
    rw [cost,leafCost]
    have e : formulaRank (Formula.fromSentence (free := F) a) = formulaRank a := by
      cases F with
      | nil => rfl
      | cons i G =>
        let r : VariableRenaming ([] : Ctx) (i::G) := VariableRenaming.empty
        change formulaRank (a.renameFree r) = _
        have eq : a.renameFree r = a.substituteFree (VariableSubstitution.of_renaming r) :=
          (@Formula.substituteMapped_of_renaming language [] [] (i::G) r a).symm
        rw [eq,Formula.substituteFree,formulaRank_subst]
    omega
  | modus_ponens l r _ ih =>
    rw [cost]
    rw [formulaRank] at ih
    omega
  | forall_generalization _ _ => rw [cost]; omega
  | @free_strengthening F i p d ih =>
    rw [cost]
    have eq : p.weakenFree i = p.substitute (.map VariableSubstitution.boundId
        (VariableSubstitution.of_renaming (VariableRenaming.weaken i))) :=
      (@Formula.substituteMapped_of_renaming language [] F (i::F) (fun j => .there j) p).symm
    have e : formulaRank (p.weakenFree i) = formulaRank p := by rw [eq,formulaRank_subst]
    rw [e] at ih
    exact ih
  | free_substitution _ _ ih =>
    rw [cost, Formula.substituteFree, formulaRank_subst]
    exact ih

/-- Uniform compilation for every unannotated proof of the intermediate
Hilbert kernel with arithmetic and full class comprehension. -/
theorem compile (D : HilbertDerivation Core F p) :
    ∃ (d : Nat) (op : Op), d ≤ cost D ∧
      ∀ m V, cost D ≤ V → Scoped [] [] p m V d op := by
  induction D with
  | logical_axiom a =>
    obtain ⟨d,op,le,run⟩ := logical a
    refine ⟨d,op,?_,fun m V wide => run m V ?_⟩
    · rw [cost,leafCost]; omega
    · rw [cost,leafCost] at wide; omega
  | theory_axiom h =>
    obtain ⟨d,op,le,run⟩ := core h
    refine ⟨d,op,by rw [cost]; exact le,fun m V wide => liftSentence (run m V ?_)⟩
    rw [cost,leafCost] at wide
    omega
  | @modus_ponens F a b l r left right =>
    obtain ⟨d,op,ld,execL⟩ := left
    obtain ⟨e,fn,re,execR⟩ := right
    refine ⟨cutCost e (cutCost d 0), twoCuts 0 fn op (.call 1 [0,2]), ?_,?_⟩
    · rw [cost]; unfold cutCost; omega
    intro m V wide
    rw [cost] at wide
    have := rank_le r
    exact arrowOut (by omega) (execR m V (by omega)) (execL m V (by omega))
  | @forall_generalization F i a D ih =>
    obtain ⟨d,op,le,run⟩ := ih
    refine ⟨cutCost 0 d,.alloc (.shuffle [0] 2 op) (List.range 1) (.call 1 [0]),?_,?_⟩
    · rw [cost]; unfold cutCost; omega
    intro m V wide
    rw [cost] at wide
    have u : formulaRank (a.forallFreeTop i) ≤ V := by omega
    exact universalIn (a := a) u (run m V (by omega))
  | free_strengthening _ ih =>
    obtain ⟨d,op,le,run⟩ := ih
    refine ⟨d,op,by rw [cost]; exact le,fun m V wide => strengthen (run m V ?_)⟩
    rwa [cost] at wide
  | free_substitution ρ _ ih =>
    obtain ⟨d,op,le,run⟩ := ih
    refine ⟨d,op,by rw [cost]; exact le,fun m V wide =>
      freeSubst ρ (fun _ => valueTerm_all _) (run m V ?_)⟩
    rwa [cost] at wide

/-- A kernel proof can be used under extra hypotheses, after previous
scope extensions and at any sufficient common width and grade. -/
theorem inContext (D : HilbertDerivation Core F p) (K : Book F) (Γ : Assumptions F) :
    ∃ op, ∀ m V d, cost D ≤ V → cost D ≤ d → Scoped K Γ p m V d op := by
  obtain ⟨e,code,le,run⟩ := compile D
  refine ⟨.shuffle [0] (Γ.length+1) code,?_⟩
  intro m V d wide paid x s E vs keep live money book frame
  exact inScope (K := K) (Γ := Γ) (run m V wide)
    x s E vs keep live (money.shorten (le.trans paid)) book frame

end Q5Bounds.Q5.Lower.RawKernel
