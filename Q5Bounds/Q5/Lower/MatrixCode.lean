import Q5Bounds.Q5.Lower.ClockRank
import Q5Bounds.Q5.Lower.CodePair

/-! # Coding the arithmetic matrix of a numerical request

The code uses a constructor tag and a payload. Function and relation
symbols determine their argument lengths, so the argument decoder knows
when to stop. Both binders and equality carry the sort.
-/

namespace Q5Bounds.Q5.Lower.MatrixCode
open LaverWA0
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)

open CodePair (join bound step)
open private Q5Bounds.Q5.Lower.Clock.nodes Q5Bounds.Q5.Lower.Clock.tupleBound
  from Q5Bounds.Q5.Lower.ClockRank
open private LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.neg
  LaverWA0.SetArithmetic.conj LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  from Q5Bounds.Theory.Arithmetic
open Clock (nodes tupleBound)

private def func : sig.FuncSymbol → Nat
  | .zero => 0
  | .succ => 1
  | .add => 2
  | .mul => 3

private def kind : sig.SortSymbol → Nat
  | .num => 0
  | .set => 1

variable {B F : SortContext sig}

mutual
  def term : {i : sig.SortSymbol} → Term sig B F i → Nat
    | _, .bvar x => join 0 x.index
    | _, .fvar x => join 1 x.index
    | _, .app f args => join 2 (join (func f) (terms args))

  def terms : {is : SortContext sig} → Arguments sig B F is → Nat
    | _, .nil => 0
    | _, .cons t ts => join (term t) (terms ts)
end

def form : {B F : SortContext sig} → Formula sig B F → Nat
  | _, _, .falsum => join 0 0
  | _, _, .truth => join 1 0
  | _, _, .rel _ ts => join 2 (terms ts)
  | _, _, .equal (sort := i) t u => join 3 (join (kind i) (join (term t) (term u)))
  | _, _, .neg p => join 4 (form p)
  | _, _, .conj p q => join 5 (join (form p) (form q))
  | _, _, .disj p q => join 6 (join (form p) (form q))
  | _, _, .imp p q => join 7 (join (form p) (form q))
  | _, _, .iff p q => join 8 (join (form p) (form q))
  | _, _, .forallE i p => join 9 (join (kind i) (form p))
  | _, _, .existsE i p => join 10 (join (kind i) (form p))

def encode (p : Matrix) : Nat := form p

private theorem idx {C : SortContext sig} {i : sig.SortSymbol} (x : Variable C i) :
    x.index < C.length := by
  induction x with
  | here => simp [Variable.index]
  | there _ ih => simpa [Variable.index]

private theorem pair {x y i j : Nat} (l : x ≤ bound i) (r : y ≤ bound j) :
    join x y ≤ bound (max i j + 2) :=
  step (l.trans (CodePair.mono (Nat.le_max_left i j)))
    (r.trans (CodePair.mono (Nat.le_max_right i j)))

private theorem nodes_pos {n : Nat} (p : HF.Formula n) : 1 ≤ nodes p := by
  cases p <;> rw [nodes] <;> omega

private theorem term_bound (S : SetArithmetic.Symbols) {B F : SortContext sig} {n : Nat}
    (s : SetArithmetic.Slots B F n) (z : Fin n) : (t : Term sig B F N) →
    term t ≤ bound (B.length + F.length + 16 * nodes (SetArithmetic.graph S s z t))
  | .bvar i => by
    rw [term,SetArithmetic.graph,nodes]
    have := idx i
    exact (pair (CodePair.self 0) (CodePair.self i.index)).trans (CodePair.mono (by omega))
  | .fvar i => by
    rw [term,SetArithmetic.graph,nodes]
    have := idx i
    exact (pair (CodePair.self 1) (CodePair.self i.index)).trans (CodePair.mono (by omega))
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [term,terms,func]
    have := nodes_pos (SetArithmetic.graph S s z (.app Item1SchemaChallenge.Func.zero .nil))
    exact (pair (CodePair.self 2) (pair (CodePair.self 0) (CodePair.self 0))).trans
      (CodePair.mono (by omega))
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    have l := term_bound S s.up 0 a
    simp only [term,terms,func,SetArithmetic.graph,LaverWA0.SetArithmetic.ex,
      LaverWA0.SetArithmetic.conj,LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self 2) (pair (CodePair.self 1) (pair l (CodePair.self 0)))).trans
      (CodePair.mono (by omega))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    have l := term_bound S s.up.up 1 a
    have r := term_bound S s.up.up 0 b
    simp only [term,terms,func,SetArithmetic.graph,LaverWA0.SetArithmetic.ex,
      LaverWA0.SetArithmetic.conj,LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self 2)
      (pair (CodePair.self _) (pair l (pair r (CodePair.self 0))))).trans
        (CodePair.mono (by omega))
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

/-- A variable costs its index in this estimate. Passing through a binder
increases the available index range by one, even if the term is reused
many times in the translated formula. -/
private theorem form_bound (S : SetArithmetic.Symbols) {n : Nat}
    (s : SetArithmetic.Slots B F n) (p : Formula sig B F) (a : Arithmetic p) :
    form p ≤ bound (B.length + F.length + 16 * nodes (SetArithmetic.formula S s p)) := by
  induction p generalizing n with
  | truth | falsum =>
    simp only [form,SetArithmetic.formula,nodes]
    exact (pair (CodePair.self _) (CodePair.self 0)).trans (CodePair.mono (by omega))
  | rel => exact a.elim
  | @equal B F i t u =>
    change i = N at a
    subst i
    have l := term_bound S s.up 0 t
    have r := term_bound S s.up 0 u
    simp only [N,form,kind,SetArithmetic.formula,LaverWA0.SetArithmetic.ex,
      LaverWA0.SetArithmetic.conj,LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self 3) (pair (CodePair.self 0) (pair l r))).trans
      (CodePair.mono (by omega))
  | neg p ih =>
    have l := ih s a
    simp only [form,SetArithmetic.formula,LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self 4) l).trans (CodePair.mono (by omega))
  | imp p q ih jh | disj p q ih jh | conj p q ih jh | iff p q ih jh =>
    have l := ih s a.1
    have r := jh s a.2
    simp only [form,SetArithmetic.formula,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self _) (pair l r)).trans (CodePair.mono (by omega))
  | forallE i p ih | existsE i p ih =>
    obtain ⟨rfl,h⟩ := a
    have l := ih s.bind h
    simp only [N,form,kind,SetArithmetic.formula,LaverWA0.SetArithmetic.ex,
      LaverWA0.SetArithmetic.conj,LaverWA0.SetArithmetic.neg,nodes]
    exact (pair (CodePair.self _) (pair (CodePair.self 0) l)).trans
      (CodePair.mono (by simp only [List.length_cons]; omega))

theorem small {p : Matrix} {T : Theory lang} (hp : RawEndpoint.Bounded p)
    (D : Request T p) : encode p ≤ 2^(2^(128*(proofSize D+1))) := by
  let e : Sentence sig := .existsE N p
  let q := SetArithmetic.sentence ArithmeticPath.canonical e
  have h : nodes q ≤ formulaSize (RawEndpoint.translation e) := tupleBound q (B := []) Fin.elim0
  have k : 0 + formulaSize (RawEndpoint.translation e) + 1 ≤ proofSize D := conclusionCost D
  have l := form_bound ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind p hp.arithmetic
  have a : nodes (SetArithmetic.formula ArithmeticPath.canonical
      LaverWA0.SetArithmetic.noSlots.bind p) ≤ nodes q := by
    simp only [q,e,N,SetArithmetic.sentence,SetArithmetic.formula,LaverWA0.SetArithmetic.ex,
      LaverWA0.SetArithmetic.conj,LaverWA0.SetArithmetic.neg,nodes]
    omega
  exact l.trans (CodePair.mono (by simp only [List.length_cons,List.length_nil]; omega))

end Q5Bounds.Q5.Lower.MatrixCode
