import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCap

/-! # The sum and product terms of the common polynomial bound

For either operation, use totality on the mixed arguments x,Y and
compare the two inputs in turn. Both resulting upper bounds are
summands of the same polynomial. Its last successor makes the
inequalities strict, even if one of the factors is zero.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad get ap extra)
open Values (carry num rel relMap)
open Unpair (before plusNumber)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (laws chain first)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)} {F : HF.Formula 3}
  {x y z X Y u v p q r c : Fin n}

def ArithmeticOp (F : HF.Formula 3) : Prop := F = symbols.add ∨ F = symbols.mul

namespace ArithmeticOp

private theorem size (law : ArithmeticOp F) : depth F ≤ 200 := by
  rcases law with rfl|rfl
  · exact Values.addSize
  exact Values.mulSize

private theorem total (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (Values.value F x y) 2868 := by
  rcases law with rfl|rfl
  · exact pad (A.facts.data.sum nx ny) (by decide)
  exact A.facts.data.mulAt nx ny

private theorem commute (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (rel F x y z) 24) : Pf Γ (rel F y x z) (2^220) := by
  have B := A.facts
  rcases law with rfl|rfl
  · exact Commutative.add B.data B.compare B.left B.addInd B.ind nx ny (pad h (by decide))
  exact Commutative.mul B.data B.compare B.left B.addInd B.ind nx ny (pad h (by decide))

private theorem one (law : ArithmeticOp F) (A : Base Γ)
    (lt : Pf Γ (.mem y Y) 0) (l : Pf Γ (rel F x y u) 24) (r : Pf Γ (rel F x Y v) 24) :
    Pf Γ (before u v) (2^19) := by
  have sm : Pf Γ (before y Y) 48 := pad (Unpair.left (q:=.eq y Y) lt
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  have J : DecoderArithmetic.Monotone.Ind Γ := laws A _ (.tail _ List.mem_cons_self)
  rcases law with rfl|rfl
  · exact DecoderArithmetic.Monotone.add A.facts J sm (pad l (by decide)) (pad r (by decide))
  exact DecoderArithmetic.Monotone.mul A.facts J sm (pad l (by decide)) (pad r (by decide))

private theorem two (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (nX : Pf Γ (number X) 512)
    (nY : Pf Γ (number Y) 512) (nv : Pf Γ (number v) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (l : Pf Γ (rel F x y z) 0) (r : Pf Γ (rel F X Y v) 24) :
    Pf Γ (before z v) (2^223) := by
  refine pad (Values.pick (p:=before z v) (e:=2^222+2^221+2^21) law.size (law.total A nx nY)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t nt j
  have B := A.map i
  have L := law.one B (carry i ly) (pad (relMap i l) (by decide)) j
  let P := rel F (f Y) (f x) t
  let Q := rel F (f Y) (f X) (f v)
  have first := law.commute B (num i nx) (num i nY) j
  have last := law.commute B (num i nX) (num i nY) (relMap i r)
  have ext := Force.comp (Force.addContext Δ P) (Force.addContext (P :: Δ) Q)
  have R := law.one (x:=f Y) (u:=t) (v:=f v) (B.map ext)
    (extra Q (extra P (carry i lx))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (chain B (pad nt (by decide)) (num i nv) L
    ((R.inlineProof (extra P last)).inlineProof first)) (by decide)

private theorem second (A : Base Γ) (g : Pf Γ (plus x y z) 24) :
    Pf Γ (before y z) (2^219+22150) := by
  have B := A.facts
  exact Commutative.secondSum B.data B.compare B.left B.addInd B.ind B.difference (pad g (by decide))

theorem below (law : ArithmeticOp F) (A : Base Γ)
    (nx : Pf Γ (number x) 512) (nX : Pf Γ (number X) 512)
    (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (h : Pf Γ (rel F x y z) 0)
    (mul : Pf Γ (prodF X Y v) 24) (add : Pf Γ (plus X Y u) 24)
    (s : Pf Γ (plus v u q) 24) (t : Pf Γ (plus p q r) 24) (step : Pf Γ (successor r c) 24) :
    Pf Γ (.mem z c) (2^226) := by
  have nq : Pf Γ (number q) 512 := pad (plusNumber s) (by decide)
  have sm : Pf Γ (before z q) (2^224) := by
    rcases law with e|e <;> subst F
    · have nu : Pf Γ (number u) 512 := pad (plusNumber add) (by decide)
      have a := two (F:=symbols.add) (.inl rfl) A nx nX nY nu lx ly h add
      exact pad (chain A nu nq a (second A s)) (by decide)
    · have nv := Commutative.mulNumber mul
      have a := two (F:=symbols.mul) (.inr rfl) A nx nX nY nv lx ly h mul
      exact pad (chain A nv nq a (first A (pad s (by decide)))) (by decide)
  have u := chain A nq (pad (plusNumber t) (by decide)) sm (second A t)
  exact pad (ap (AddAdvance.successorTest (pad step (by decide)) z).2 u) (by decide)

end ArithmeticOp
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
