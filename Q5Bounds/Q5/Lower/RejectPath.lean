import Q5Bounds.Q5.Lower.UniformReply

/-!
# Certifying a failed check at any node of a coded proof

Register 1 holds the input. Registers 2–4 encode a finite set of marked
subtrees, and 5–8 hold a marked node, its head, rule tag and payload.
Each marked node must either fail a local test or point to a marked
premise of that rule. A genuine proof has no marked nodes reachable
from the root, by induction on that very proof. All tests run with the
same search bound, which may be arbitrarily small.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Coding (pair)
open CodePair (join)
open ProofCode (tree)
variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

def flag (i : Nat) : P := Table.row 0 (.var i) (.lit 0) (.lit 0)

private def tag (n : Nat) : P := .eq (.var 7) (.lit n)

/-- Generalisation and strengthening have one direct child. MP may
choose either premise. A substitution may use only its proof operand. -/
def child : P :=
  .either (.both (.either (tag 29) (tag 30)) (flag 8))
    (.ex 9 (.ex 10 (.both (.eq (.var 8) (pair (E.var 9) (.var 10)))
      (.either (.both (tag 28) (.either (flag 9) (flag 10))) (.both (tag 31) (flag 10))))))

def step (bad : P) : P :=
  .ex 6 (.ex 7 (.ex 8 (.both
    (.eq (.var 5) (pair (E.var 6) (pair (E.var 7) (.var 8))))
    (.either bad child))))

def report (bad : P) : P :=
  .ex 2 (.ex 3 (.ex 4 (.both
    (.all 5 (.imp (flag 5) (step bad)))
    (.ex 5 (.ex 6 (.both (.eq (.var 1) (pair (E.var 6) (.var 5))) (flag 5)))))))

/-- The local test gets the actual fields, after successful decoding.
It needs no assumption on the other registers or the search limit. -/
def Safe (T : Theory lang) (bad : P) : Prop :=
  ∀ {F : SortContext lang} {a : OpenFormula lang F} (D : HilbertDerivation T F a)
    (L : Nat) (ρ : Nat → Nat), ρ 5 = tree D → ρ 5 = join (ρ 6) (join (ρ 7) (ρ 8)) →
    ¬ bad.limited L ρ

def Child (marked : Nat → Prop) (k v : Nat) : Prop :=
  ((k = 29 ∨ k = 30) ∧ marked v) ∨ ∃ x y, v = join x y ∧
    ((k = 28 ∧ (marked x ∨ marked y)) ∨ (k = 31 ∧ marked y))

private theorem leaves (marked : Nat → Prop) {k v : Nat} (h : k ≤ 27) :
    ¬ Child marked k v := by
  intro c
  rcases c with ⟨hk,_⟩ | ⟨_,_,_,⟨hk,_⟩ | ⟨hk,_⟩⟩ <;> omega

/-- Marking the root forces a marked premise at every further node. -/
theorem unmarked (marked : Nat → Prop)
    (follow : ∀ {G : SortContext lang} {b : OpenFormula lang G} (E : HilbertDerivation T G b),
      marked (tree E) → ∃ h k v, tree E = join h (join k v) ∧ Child marked k v)
    (D : HilbertDerivation T F a) : ¬ marked (tree D) := by
  induction D with
  | logical_axiom ax =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    have small : ProofCode.tag ax ≤ 27 := by cases ax <;> simp [ProofCode.tag]
    exact leaves marked (by omega) c
  | theory_axiom ax =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    exact leaves marked (by omega) c
  | modus_ponens a b i j =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨hk,_⟩ | ⟨x,y,eq,c⟩
    · omega
    obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.2.2.trans eq)
    rcases c with ⟨_,l|r⟩ | ⟨hk,_⟩
    · exact i l
    · exact j r
    · omega
  | forall_generalization _ ih | free_strengthening _ ih =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨_,l⟩ | ⟨_,_,_,⟨hk,_⟩ | ⟨hk,_⟩⟩
    · exact ih (e.2.2.symm ▸ l)
    all_goals omega
  | free_substitution σ a ih =>
    intro m
    obtain ⟨h,k,v,e,c⟩ := follow _ m
    rw [tree,CodePair.join_eq,CodePair.join_eq] at e
    rcases c with ⟨hk,_⟩ | ⟨x,y,eq,c⟩
    · omega
    obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.2.2.trans eq)
    rcases c with ⟨hk,_⟩ | ⟨_,r⟩
    · omega
    · exact ih r

private def Seen (L l d m i : Nat) : Prop :=
  let r := join 0 (join i (join 0 0))
  r < l ∧ ∃ q, q < L ∧ d = q * (m * (r+1) + 1) + 1

private def atNode (ρ : Nat → Nat) (h k v : Nat) :=
  extend (extend (extend ρ 6 h) 7 k) 8 v

private theorem followStep {bad : P} (safe : Safe T bad)
    (D : HilbertDerivation T F a) (L : Nat) (ρ : Nat → Nat)
    (node : ρ 5 = tree D) (ok : (step bad).limited L ρ) :
    ∃ h k v, tree D = join h (join k v) ∧
      Child (fun i => i < L ∧ Seen L (ρ 2) (ρ 3) (ρ 4) i) k v := by
  change ∃ h, h < L ∧ ∃ k, k < L ∧ ∃ v, v < L ∧
    ρ 5 = join h (join k v) ∧
    (bad.limited L (atNode ρ h k v) ∨ child.limited L (atNode ρ h k v)) at ok
  obtain ⟨h,_,k,_,v,hv,eq,failure | next⟩ := ok
  · exact (safe D L (atNode ρ h k v) node eq failure).elim
  refine ⟨h,k,v,node.symm.trans eq,?_⟩
  let seen := Seen L (ρ 2) (ρ 3) (ρ 4)
  change ((k = 29 ∨ k = 30) ∧ seen v) ∨
    ∃ x, x < L ∧ ∃ y, y < L ∧ v = join x y ∧
      ((k = 28 ∧ (seen x ∨ seen y)) ∨ (k = 31 ∧ seen y)) at next
  rcases next with ⟨t,s⟩ | ⟨x,hx,y,hy,e,c⟩
  · exact .inl ⟨t,hv,s⟩
  refine .inr ⟨x,y,e,?_⟩
  rcases c with ⟨t,s | s⟩ | ⟨t,s⟩
  · exact .inl ⟨t,.inl ⟨hx,s⟩⟩
  · exact .inl ⟨t,.inr ⟨hy,s⟩⟩
  · exact .inr ⟨t,hy,s⟩

/-- A limited run must certify a failure all the way down. In particular,
a small search bound cannot itself justify rejection of a genuine proof. -/
theorem rejector {bad : P} (safe : Safe T bad) : Rejector T (report bad) := by
  intro p _ D n L run
  let ρ := data n (ProofCode.input D)
  change ∃ l, l < L ∧ ∃ d, d < L ∧ ∃ m, m < L ∧
    (∀ i, i < L → Seen L l d m i →
      (step bad).limited L (extend (Table.context ρ l d m) 5 i)) ∧
    ∃ t, t < L ∧ ∃ b, b < L ∧ ProofCode.input D = join b t ∧ Seen L l d m t at run
  obtain ⟨l,_,d,_,m,_,steps,t,ht,b,_,eq,root⟩ := run
  have same : tree D = t := (CodePair.join_eq.mp eq).2
  subst t
  apply unmarked (fun i => i < L ∧ Seen L l d m i) _ D ⟨ht,root⟩
  intro G q E mark
  exact followStep safe E L (extend (Table.context ρ l d m) 5 (tree E))
    rfl (steps _ mark.1 mark.2)

/-- Reject any subtree whose rule tag falls outside the proof grammar. -/
def badTag : P := .lt (.lit 31) (.var 7)

theorem badTag_safe : Safe T badTag := by
  intro G b D L ρ node fields bad
  change 31 < ρ 7 at bad
  have e := node.symm.trans fields
  cases D <;> rw [tree, CodePair.join_eq, CodePair.join_eq] at e
  case logical_axiom ax =>
    have small : ProofCode.tag ax ≤ 27 := by cases ax <;> simp [ProofCode.tag]
    omega
  all_goals omega

theorem tag_rejector : Rejector T (report badTag) := rejector badTag_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
