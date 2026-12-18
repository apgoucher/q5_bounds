import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticUniqueness
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic

/-! # Forcing the two arithmetic uniqueness laws

The source proofs have rank 2^240. The depth parameter 2^238 covers it,
and both descent and double-negation elimination start below 3*T there.
Cut the sum proof into the product proof before translating, so each
translation uses just the original eight closed facts.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

attribute [local irreducible] Force.tr

/-- The three set existence principles in the source proof's environment. -/
structure Inputs (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  seed : Pf Γ (tr w p Fin.elim0 NumberSetup.seed) h
  separate : Pf Γ (tr w p Fin.elim0 (RawSeparate.sepF Iteration.P)) h
  pairs : Pf Γ (tr w p Fin.elim0 (PureZFCore.sentence .pairing)) h

structure Equalities (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  refl : Pf Γ (tr w p Fin.elim0 Order.eqRefl) h
  symm : Pf Γ (tr w p Fin.elim0 Order.eqSymm) h
  trans : Pf Γ (tr w p Fin.elim0 Order.eqTrans) h
  mem : Pf Γ (tr w p Fin.elim0 Order.eqMem) h
  ext : Pf Γ (tr w p Fin.elim0 GroundMatrix.Equality.extF) h

structure Results (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (h : Nat) : Prop where
  add : Pf Γ (tr w p Fin.elim0 Addition.uniqueF) h
  mul : Pf Γ (tr w p Fin.elim0 Multiplication.uniqueF) h

theorem addDepth : depth Addition.uniqueF = 83 := by decide +kernel

theorem productProof :
    Deriv Iteration.assumptions Multiplication.uniqueF Addition.cap 8659 := by
  apply ((Iteration.pureAdd Iteration.addNext).cut
    (Iteration.pureMul Iteration.mulNext)).enlarge _ le_rfl
  rw [price,depth,addDepth,Multiplication.uniqueDepth]
  exact of_decide_eq_true rfl

private theorem small : ∀ u ∈ Iteration.assumptions, depth u ≤ 2^238 := by
  intro u hu
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [NumberSetup.seedDepth]; decide
  · change depth (Atoms.Equation.closeFive (Iteration.separated 0 1 2 3)) ≤ 2^238
    simp only [Atoms.Equation.closeFive,depth,Iteration.sepDepth]
    decide
  all_goals exact of_decide_eq_true rfl

private theorem supply (a : Inputs Γ w p h) (e : Equalities Γ w p h) :
    ∀ u ∈ Iteration.assumptions, Pf Γ (tr w p Fin.elim0 u) h := by
  intro u hu
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.seed
  · exact a.separate
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext
  · exact a.pairs

theorem forceProof {φ : HF.Formula 0} (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (a : Inputs Γ w p h) (e : Equalities Γ w p h) (large : 3*T ≤ h)
    (t : Deriv Iteration.assumptions φ Addition.cap d) :
    Pf Γ (tr w p Fin.elim0 φ) (h+20*d) :=
  forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    t (by decide) small L vp (fun i => i.elim0) (supply a e) large

theorem translate (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (a : Inputs Γ w p h) (e : Equalities Γ w p h) (large : 3*T ≤ h) :
    Results Γ w p (h+173180) :=
  ⟨pad (forceProof L vp a e large (Iteration.pureAdd Iteration.addNext)) (by omega),
    forceProof L vp a e large productProof⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
