import Q5Bounds.Q5.Lower.Clock

/-! The tester's width bound follows from the unannotated source
derivation. The arithmetical interpretation may enlarge the source
formula substantially. Even counting only the logical constructors
of the pure translation suffices for this direction of the estimate. -/

namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open NumericalEndpoint (translate)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.mem
  from Q5Bounds.Theory.WholenessProof
open private LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.neg
  LaverWA0.SetArithmetic.conj LaverWA0.SetArithmetic.noSlots
  from Q5Bounds.Theory.Arithmetic

private def nodes : {n : Nat} → HF.Formula n → Nat
  | _, .imp p q => nodes p + nodes q + 1
  | _, .all p => nodes p + 1
  | _, .bot | _, .eq .. | _, .mem .. => 1

private theorem tupleBound {n : Nat} {B : SortContext lang} (p : HF.Formula n)
    (s : Fin n → Term lang B [] ()) :
    nodes p ≤ formulaSize (LaverWA0.WholenessProof.onTuple p s) := by
  induction p generalizing B with
  | bot => exact le_rfl
  | eq => rw [nodes, LaverWA0.WholenessProof.onTuple, formulaSize]; omega
  | mem =>
    rw [nodes, LaverWA0.WholenessProof.onTuple, LaverWA0.WholenessProof.mem, formulaSize]
    omega
  | imp p q ih jh =>
    rw [nodes, LaverWA0.WholenessProof.onTuple, formulaSize]
    exact Nat.add_le_add_right (Nat.add_le_add (ih s) (jh s)) _
  | all p ih =>
    rw [nodes, LaverWA0.WholenessProof.onTuple, formulaSize]
    exact Nat.add_le_add_right (ih _) _

private theorem arithmeticBound {B F : SortContext sig} {n : Nat}
    (S : SetArithmetic.Symbols) (p : Formula sig B F)
    (arith : Arithmetic p) (s : SetArithmetic.Slots B F n) :
    formulaRank (translate p) ≤ 2 * nodes (SetArithmetic.formula S s p) := by
  induction p generalizing n with
  | truth | falsum => exact Nat.zero_le _
  | equal => exact Nat.zero_le _
  | rel => exact arith.elim
  | neg p ih =>
    have := ih arith s
    rw [translate, formulaRank, SetArithmetic.formula, LaverWA0.SetArithmetic.neg, nodes]
    omega
  | imp p q ih jh | disj p q ih jh | conj p q ih jh | iff p q ih jh =>
    have l := ih arith.1 s
    have r := jh arith.2 s
    simp only [translate, formulaRank, SetArithmetic.formula,
      LaverWA0.SetArithmetic.conj, LaverWA0.SetArithmetic.neg, nodes]
    omega
  | forallE u p ih =>
    obtain ⟨rfl,h⟩ := arith
    have l := ih h s.bind
    change formulaRank (translate p) + 2 ≤ _
    apply Nat.le_trans (Nat.add_le_add_right l 2)
    simp only [N,SetArithmetic.formula,nodes]
    omega
  | existsE u p ih =>
    obtain ⟨rfl,h⟩ := arith
    have l := ih h s.bind
    change max 0 (formulaRank (translate p)) ≤ _
    rw [Nat.zero_max]
    apply Nat.le_trans l
    simp only [N,SetArithmetic.formula,LaverWA0.SetArithmetic.ex,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,nodes]
    omega

theorem rankBound {T : Theory lang} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (d : Request T p) : formulaRank (translate p) + 1 ≤ 2 * proofSize d := by
  let e : Sentence sig := .existsE N p
  let q := SetArithmetic.sentence ArithmeticPath.canonical e
  have r : formulaRank (translate e) ≤ 2 * nodes q :=
    arithmeticBound ArithmeticPath.canonical e ⟨rfl,hp.arithmetic⟩ LaverWA0.SetArithmetic.noSlots
  have h : nodes q ≤ formulaSize (RawEndpoint.translation e) := tupleBound q (B := []) Fin.elim0
  have k : 0 + formulaSize (RawEndpoint.translation e) + 1 ≤ proofSize d := conclusionCost d
  change max 0 (formulaRank (translate p)) ≤ _ at r
  omega

end Q5Bounds.Q5.Lower.Clock
