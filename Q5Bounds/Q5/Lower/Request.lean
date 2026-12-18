import Q5Bounds.Q5.Lower.Superhuge

/-!
# A proof-size formulation of the lower bound

We count a Hilbert proof tree in prefix syntax. Each node pays for its rule,
its free context (one symbol per slot) and its fully expanded conclusion.
The one-sorted language has a fixed finite alphabet. Bound and free variables
use separate tags and unary de Bruijn indices. In addition we count each
substitution list, the instantiating term even when a quantifier is vacuous,
and the open template for equality substitution.

This convention measures syntax independently of the witness search and
of the Laver table. Reusing a lemma by copying its proof tree charges every
copy. A cut can instead use the lemma once, by modus ponens.
-/

namespace Q5Bounds.Q5.Lower

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof RawEndpoint
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

variable {B F : SortContext lang}

mutual
  def termSize : {s : lang.SortSymbol} → Term lang B F s → Nat
    | _, .bvar v | _, .fvar v => v.index + 2
    | _, .app _ args => argsSize args + 1

  def argsSize : {S : SortContext lang} → Arguments lang B F S → Nat
    | _, .nil => 0
    | _, .cons t rest => termSize t + argsSize rest
end

def formulaSize : {B F : SortContext lang} → Formula lang B F → Nat
  | _, _, .truth | _, _, .falsum => 1
  | _, _, .rel _ args => argsSize args + 1
  | _, _, .equal t u => termSize t + termSize u + 1
  | _, _, .neg p => formulaSize p + 1
  | _, _, .forallE _ p | _, _, .existsE _ p => formulaSize p + 1
  | _, _, .conj p q | _, _, .disj p q | _, _, .imp p q | _, _, .iff p q =>
    formulaSize p + formulaSize q + 1

def substitutionSize {G : SortContext lang} :
    {F : SortContext lang} → VariableSubstitution lang F [] G → Nat
  | [], _ => 0
  | _ :: _, θ => termSize (θ .here) + 1 + substitutionSize (fun v => θ (.there v))

def annotationSize {p : OpenFormula lang F} : HilbertBaseAxiom lang p → Nat
  | .forall_specialization _ _ t | .exists_introduction _ _ t => termSize t
  | .equality_substitution _ _ _ body => formulaSize body
  | _ => 0

variable {T U : Theory lang} {p : OpenFormula lang F}

def proofSize {T : Theory lang} {F : SortContext lang} {p : OpenFormula lang F}
    (d : HilbertDerivation T F p) : Nat :=
  F.length + formulaSize p + 1 +
    match d with
    | .logical_axiom a => annotationSize a
    | .theory_axiom _ => 0
    | .modus_ponens a b => proofSize a + proofSize b
    | .forall_generalization a | .free_strengthening a => proofSize a
    | .free_substitution θ a => substitutionSize θ + proofSize a

theorem conclusionCost (d : HilbertDerivation T F p) :
    F.length + formulaSize p + 1 ≤ proofSize d := by
  cases d <;> rw [proofSize] <;> omega

theorem proofSize_extend (sub : ∀ s, T s → U s) (d : HilbertDerivation T F p) :
    proofSize (extendProof sub d) = proofSize d := by
  induction d <;> simp only [extendProof, proofSize, *]

abbrev Matrix := Formula sig [N] []

def witnessed (p : Matrix) (n : Nat) : Prop :=
  p.satisfies ((Env.empty (M := fullModel)).pushBound (sort := N) n)

abbrev Request (T : Theory lang) (p : Matrix) :=
  HilbertDerivation T [] (translation (.existsE N p))

/-- The witness bound is strict. Only the length of the actual proof is
restricted. There is no extra condition on proof annotations or on a
hypothetical successful compilation. -/
def WitnessBound (T : Theory lang) (m L : Nat) : Prop :=
  ∀ {p : Matrix}, Bounded p → ∀ d : Request T p, proofSize d ≤ L →
    ∃ n, n < m ∧ witnessed p n

namespace WitnessBound

variable {m m' L L' : Nat}

theorem mono (h : WitnessBound T m L) (hm : m ≤ m') (hl : L' ≤ L) :
    WitnessBound T m' L' := by
  intro p hp d hd
  obtain ⟨n, hn, hw⟩ := h hp d (Nat.le_trans hd hl)
  exact ⟨n, Nat.lt_of_lt_of_le hn hm, hw⟩

/-- Any lower bound on the first possible witness is a strict lower bound
on the table height. This also applies to a uniquely specified number. -/
theorem lower (h : WitnessBound T m L) {p : Matrix}
    (hp : Bounded p) (d : Request T p) (hd : proofSize d ≤ L)
    {b : Nat} (min : ∀ n, witnessed p n → b ≤ n) : b < m := by
  obtain ⟨n, hn, hw⟩ := h hp d hd
  exact Nat.lt_of_le_of_lt (min n hw) hn

end WitnessBound

end Q5Bounds.Q5.Lower
