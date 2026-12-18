import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective

/-! The numerical pair graph is functional. The same two arguments
choose the same half of a square interval. In that half, identify
the initial square and then the one or two successive sums. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad get extra)
open Source.Forcing.Arithmetic.Test (pairF)
open Unpair (before)
open Unpair.LeftProof (sameMul sameAdd moveSum)
open Tag.Shell (RowAt expose)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z w k l p q r s : Fin n}

private theorem mixed (A : Base Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 24) (le : Pf Γ (before y x) 48) : Pf Γ (.eq z w) 250000 := by
  have t := Strict.strictWeak A.facts ny nx lt le
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have bad : Pf Γ .bot 70000 :=
    ((((no.allE x).allE x).mp t).mp t).enlarge (of_decide_eq_true rfl) (by decide)
  exact (extra ((HF.Formula.eq z w).imp .bot) bad).impI.classical.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem sameRow (A : Base Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s w x y) :
    Pf Γ (.eq z w) 250000 := by
  have D := A.facts.data
  have C := A.facts.compare
  have E := D.basis.env
  have ls := L.square
  have rs := R.square
  have lm := L.middle
  have rm := R.middle
  cases L.part with
  | low x h t =>
    cases R.part with
    | low _ _ t' =>
      have e := sameMul D C (pad ls (by decide)) (pad rs (by decide))
      exact pad (sameAdd D C (moveSum E e t) t') (by decide)
    | high _ le _ => exact mixed A (Difference.guards rm).2 (Difference.guards lm).2 h le
  | high y le t =>
    cases R.part with
    | low _ h _ => exact mixed A (Difference.guards lm).2 (Difference.guards rm).2 h le
    | high _ _ t' =>
      have e := sameMul D C (pad ls (by decide)) (pad rs (by decide))
      have m := sameAdd D C (moveSum E e lm) rm
      let P := HF.Formula.eq q s
      have B := (A.map (Force.addContext Γ P)).facts
      have a : Pf (P :: Γ) P 17322 := get List.mem_cons_self
      have j := sameAdd B.data B.compare (moveSum B.data.basis.env a (extra P t)) (extra P t')
      exact pad (j.inlineProof m) (by decide)

theorem pairSame (A : Base Γ) (g : Pf Γ (pairF x y z) 0) (h : Pf Γ (pairF x y w) 0) :
    Pf Γ (.eq z w) 300000 := by
  have B : Tag.Numeric Γ := ⟨A.facts,Grow.laws A⟩
  refine pad (expose (x:=x) (y:=y) (z:=z) (u:=z) (v:=w) (d:=255100) B g ?_) (by decide)
  intro m Δ f a k p q l
  have t := Values.carry a h
  rw [Line.rename_pair] at t
  refine expose (x:=f x) (y:=f y) (z:=f w) (u:=f z) (v:=f w) (d:=250000) (B.map a) t ?_
  intro m' Δ' f' a' k' p' q' r
  exact sameRow ((A.map a).map a') (l.map a') r

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
