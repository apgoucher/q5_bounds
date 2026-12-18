import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSum

/-! # Intervals of the numerical pairing function

A shell with index k stores the two graph rows p=k² and q=p+k.
Below its midpoint, the code is p+x with x<k. From its midpoint
onwards, it is q+y with y≤k. The right boundary is q+(k+1).
The product successor equations identify that boundary with (k+1)².
For k<l the boundary is at most l², by monotonicity in both factors.
-/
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
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}

inductive Part (Γ : List (HF.Formula n)) (k p q z : Fin n) : Fin n → Fin n → Prop where
  | low (x : Fin n) (lt : Pf Γ (.mem x k) 24) (last : Pf Γ (plus p x z) 48) :
      Part Γ k p q z x k
  | high (y : Fin n) (le : Pf Γ (before y k) 48) (last : Pf Γ (plus q y z) 48) :
      Part Γ k p q z k y

structure RowAt (Γ : List (HF.Formula n)) (k p q z x y : Fin n) : Prop where
  square : Pf Γ (prodF k k p) 24
  middle : Pf Γ (plus p k q) 48
  part : Part Γ k p q z x y

theorem RowAt.map (R : RowAt Γ k p q z x y) (h : Force.extend f Γ Δ) :
    RowAt Δ (f k) (f p) (f q) (f z) (f x) (f y) := by
  refine ⟨prodMap h R.square,plusMap h R.middle,?_⟩
  cases R.part with
  | low a l t => exact .low _ (carry h l) (plusMap h t)
  | high b l t => exact .high _ (carry h l) (plusMap h t)

theorem RowAt.index (R : RowAt Γ k p q z x y) : Pf Γ (number k) 512 :=
  (Difference.guards R.middle).2

theorem RowAt.value (R : RowAt Γ k p q z x y) : Pf Γ (number z) 512 := by
  cases R.part with
  | low a l t => exact pad (plusNumber t) (by decide)
  | high b l t => exact pad (plusNumber t) (by decide)

theorem first (A : Numeric Γ) (t : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 :=
  Commutative.firstSum A.facts.data A.facts.compare A.facts.difference t

theorem RowAt.lower (R : RowAt Γ k p q z x y) (A : Numeric Γ) :
    Pf Γ (before p z) (2^222) := by
  have nz := R.value
  have m := R.middle
  cases R.part with
  | low a l t => exact pad (first A t) (by decide)
  | high b l t =>
    exact Commutative.chain A.facts.data A.facts.difference (pad (plusNumber m) (by decide))
      nz (pad (first A m) (by decide)) (pad (first A t) (by decide))

theorem RowAt.upper (R : RowAt Γ k p q z x y) (A : Numeric Γ)
    (h : Pf Γ (successor k a) 24) (t : Pf Γ (plus q a b) 48) :
    Pf Γ (.mem z b) 720000 := by
  have m := R.middle
  cases R.part with
  | low x l w =>
    have g := Sum.strict A l w m
    exact pad (Strict.strictWeak A.facts (pad (plusNumber m) (by decide))
      (pad (plusNumber t) (by decide)) g (first A t)) (by decide)
  | high y l w =>
    let P := HF.Formula.mem y a
    have v := ap (AddAdvance.successorTest (pad h (by decide)) y).2 l
    have g := Sum.strict (i:=y) (j:=a) (A.map (Force.addContext Γ P))
      (get List.mem_cons_self) (extra P w) (extra P t)
    exact pad (g.inlineProof v) (by decide)

theorem RowAt.next (R : RowAt Γ k p q z x y) (A : Numeric Γ)
    (h : Pf Γ (successor k a) 24) (t : Pf Γ (plus q a b) 48) :
    Pf Γ (prodF a a b) (2^218+4081) :=
  Unpair.advanceProduct A.facts.data (A.facts.left.atRow (pad h (by decide))
    (pad R.square (by decide)) (pad R.middle (by decide))) (pad h (by decide))
    (pad t (by decide))

theorem squares (A : Numeric Γ) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (l : Pf Γ (before a b) 48) (x : Pf Γ (prodF a a p) 48)
    (y : Pf Γ (prodF b b q) 24) : Pf Γ (before p q) (2^222+128) := by
  have D := A.facts.data
  refine pad (Values.pick (p:=before p q) (e:=2^222) Values.mulSize (D.mulAt na nb)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f g t nt h
  have B := A.map g
  have F := B.facts
  have lt : Pf Δ (before (f a) (f b)) 48 := carry g l
  have u : Pf Δ (prodF (f a) (f b) t) 48 := pad h (by decide)
  have v := Commutative.mul F.data F.compare F.left F.addInd F.ind (num g na) (num g nb) u
  have J : DecoderArithmetic.Monotone.Ind Δ := B.laws _ (.tail _ List.mem_cons_self)
  have left := DecoderArithmetic.Monotone.mul F J lt (prodMap g x) u
  let P := prodF (f b) (f a) t
  have c := Force.addContext Δ P
  have r := DecoderArithmetic.Monotone.mul (x:=f b) (u:=t) (F.map c)
    (Values.closedMap c J) (extra P lt) (get List.mem_cons_self) (extra P (pad (prodMap g y) (by decide)))
  exact Commutative.chain (x:=f p) (t:=t) (z:=f q) F.data F.difference
    (pad nt (by decide)) (num g (Commutative.mulNumber y))
    (pad left (by decide)) (pad (r.inlineProof v) (by decide))

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
