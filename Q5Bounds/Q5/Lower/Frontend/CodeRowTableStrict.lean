import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

/-! # Strict growth of comparison addresses

When both inputs increase strictly, the larger input also increases
strictly. The two resulting codes lie in disjoint successive square
intervals, even if the order of the inputs changes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap prodMap before plusNumber splitAt)
open Values (num carry succMap)
open GraphKit (depth depth_and depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s w : Fin n}

private theorem betweenNext (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w i j)
    (lt : Pf Γ (.mem k l) 24) (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) : Pf Γ (.mem z w) (2^223+2^219) := by
  have g := L.upper A su t
  have m := L.next A su t
  have le := Unpair.successorBelow A.facts.data (Sum.comparisons A) su R.index lt
  let P := prodF a a b
  let Q := before a l
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have e := squares (a:=a) (b:=l) (p:=b) (q:=r) B (extra _ (extra _ (pad na (by decide))))
    (extra _ (extra _ R.index)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ R.square))
  have w := (e.inlineProof (extra P le)).inlineProof m
  have v := Strict.strictWeak A.facts (pad nb (by decide)) (Commutative.mulNumber R.square) g w
  have u := Strict.strictWeak A.facts (Commutative.mulNumber R.square) R.value v (R.lower A)
  exact pad u (by decide)

theorem separated (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w i j)
    (lt : Pf Γ (.mem k l) 24) : Pf Γ (.mem z w) (2^223+2^220) := by
  refine pad (Values.pickSucc (p:=.mem z w) (e:=2^223+2^219+100) A.facts.data L.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber L.middle) (by decide)
  refine pad (Values.pick (p:=.mem (f z) (f w)) (e:=2^223+2^219) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  exact betweenNext (a:=g a) (b:=b) (A.map J) (L.map J) (R.map J) (carry J lt) su' na' t' nb

private theorem maxStrict (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s w i j) (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) :
    Pf Γ (.mem k l) 66000 := by
  have c := R.index
  cases L.part with
  | low _ _ _ =>
    cases R.part with
    | low _ _ _ => exact pad b (by decide)
    | high _ h f => exact pad (Strict.strictWeak A.facts (Difference.guards f).2 c b h) (by decide)
  | high _ _ _ =>
    cases R.part with
    | low _ h f =>
      exact pad (Difference.trans A.facts.data A.facts.difference (Difference.guards f).2 c
        (pad a (by decide)) (pad h (by decide))) (by decide)
    | high _ _ _ => exact pad a (by decide)

theorem pairGrowth (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s w i j) (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) :
    Pf Γ (.mem z w) (2^223+2^221) := by
  have e := Force.addContext Γ (.mem k l)
  have u := separated (A.map e) (L.map e) (R.map e) (get List.mem_cons_self)
  exact pad (u.inlineProof (maxStrict A L R a b)) (by decide)

open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem absurd (A : Numeric Γ) (a : Pf Γ (.mem x i) 0)
    (eq : Pf Γ (.eq x i) d) : Pf Γ .bot (d+64) := by
  have E := A.facts.data.basis.env
  have v := ap (E.mem eq (E.refl i)) a
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE i).allE i).mp v).mp v).enlarge (of_decide_eq_true rfl) (by omega)

/-- Both projections strictly increasing suffice. Use the existing
equational case eliminator with the impossible equality x=i as target. -/
theorem pairStrict (A : Numeric Γ) (g : Pf Γ (pairF x y z) 0) (h : Pf Γ (pairF i j w) 0)
    (a : Pf Γ (.mem x i) 0) (b : Pf Γ (.mem y j) 0) : Pf Γ (.mem z w) (2^224) := by
  let P := (HF.Formula.mem z w).imp .bot
  have e := Force.addContext Γ P
  have B := A.map e
  have contra : Pf (P::Γ) (.eq x i) (2^223+2^222) := by
    refine pad (expose (d:=2^223+2^221+5300) B (extra P g) ?_) (by decide)
    intro m Δ f c k p q L
    have H := carry c (extra P h)
    rw [Line.rename_pair] at H
    refine expose (d:=2^223+2^221+200) (B.map c) H ?_
    intro m' Θ u d l r s R
    have t := Force.comp c d
    have lt := pairGrowth (B.map t) (L.map d) R (carry t (extra _ a)) (carry t (extra _ b))
    have no : Pf Θ ((HF.Formula.mem (u (f z)) (u (f w))).imp .bot) 0 :=
      get (t P List.mem_cons_self)
    exact (extra ((HF.Formula.eq (u (f x)) (u (f i))).imp .bot) (ap no lt)).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)
  exact (absurd B (extra P a) contra).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
