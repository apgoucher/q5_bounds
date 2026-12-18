import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBase
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # Recovering the empty numeral within the parser's own list of axioms

The input theory already provides an inductive set. Open it, use the
first clause to obtain an empty member, and discard the set and the
membership proof. With equality, extensionality and pairing in scope
the smaller arithmetic calculus now gives the empty numeral directly.
The ground setup is one instance of this argument. An inner decoder
using a different list of axioms needs these laws in that list and
their translations in its forcing site.

## Paper plan for the remaining reflexive path

For a number r let c(r) be the address J(0,J(r,J(0,0))). Choose an
upper bound l strictly above c(r), then a positive common multiple M
of all i+1 for i<l. The latter exists by internal induction on l,
starting with one and multiplying the previous witness by l+1.
The witness for d is the modulus 1+M(c(r)+1) times one. This gives
both root markings with the same quotient one.

Suppose i is marked. Put b=c(i)+1 and a=c(r)+1. Its quotient q satisfies
(1+Mb)q=1+Ma. Since 1 ≤ b and q is positive, q ≤ a ≤ l ≤ M. Here l
divides M and l is positive. Write q=1+h to get h+M(bq)=Ma with h<M.
If bq<a the equation implies h≥M. If bq>a the product already exceeds
Ma. Hence h=0 and b=a, so two pair cancellations give i=r. In the
compiled tail this equality and the negative equality assumption give
the compiled test 0<0. Open its two witnesses and use emptiness of
the second to contradict the membership in the test. This suffices
for the requested existential successor by contradiction.

This outline still needs priced internal proofs of the elementary
order and arithmetic laws, totality and cancellation of numerical
pairs, common multiples and this divisor argument. No external
enumeration of the numbers in a possibly nonstandard input is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open AddSeed (Pf get)

private theorem fromSeed (x : Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0) :
    Pf Γ (ex (empty 0)) 132 := by
  let u := LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1))
  let Δ := u :: Γ.map (rename Fin.succ)
  let v := andF (empty (0 : Fin (n+2))) (.mem 0 1)
  have i : Pf Δ u 0 := get List.mem_cons_self
  have h : Pf Δ (ex v) 24 := i.left (of_decide_eq_true rfl)
  have a : Pf (v :: Δ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have t := (a.left (of_decide_eq_true rfl)).exFresh (of_decide_eq_true rfl)
  have b : Pf Δ (ex (empty 0)) 84 :=
    h.exE t (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact x.exE b (of_decide_eq_true rfl) (of_decide_eq_true rfl)

variable {Λ : List (HF.Formula 1)}

theorem originOfLaws (a : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ) :
    Closed (Prepared.inputs Λ) origin := by
  have E : AddSeed.Env Λ := ⟨⟨a.refl,a.symm,a.trans,a.mem⟩,ext,pair⟩
  let p := ex (empty (0 : Fin 2))
  have e : Pf Λ p 132 := fromSeed (get seed)
  have h : Pf (p :: Λ) (closedAtInput origin) 244 :=
    originProof (E.push p) (get List.mem_cons_self)
  have t := h.inlineProof e
  exact (t.weaken (Θ:=Prepared.inputs Λ) (fun _ hi => .tail _ (.tail _ hi))).enlarge
    (by decide) (by decide)

theorem originInSetup (Ω : List (HF.Formula 1)) :
    Closed (Prepared.inputs (setupTheory Ω)) origin :=
  originOfLaws (inputEquality _) (setupExt Ω) (inputPairing _)
    (inductionKept (.tail _ (numberSeed _)))

theorem parseFromLaws (a : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (h : Closed (Prepared.inputs Λ) unpair)
    (l : Closed (Prepared.inputs Λ) reflexive) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse h l (originOfLaws a ext pair seed)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
