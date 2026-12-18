import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead

/-! # Reading the arithmetic successor from a compiled sum

The graph for the literal one provides an empty set and its successor.
Advance the zero row of addition by that successor. Uniqueness of the
sum identifies the output with the successor of the left argument.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get pad)
open SetArithmetic (rename two)
open MP.Witness.Reach (Base)
open private Difference.addOne from Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferencePositive
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z t : Fin n}

private theorem nextSum (A : Commutative.Facts Γ)
    (add : Pf Γ (plus x y z) 48) (e : Pf Γ (empty t) 24)
    (s : Pf Γ (successor t y) 24) : Pf Γ (successor x z) 24048 := by
  have nx := (Difference.guards add).1
  have zero := Unpair.sumZero A.data.basis.env (pad nx (by decide)) e
  refine Values.pickSucc (e:=24000) A.data nx (of_decide_eq_true rfl) ?_
  intro m Δ g u j _ r
  have B := A.map u
  have plusOne := Difference.addOne B.data (Unpair.plusMap u zero) (Values.succMap u s)
    (pad r (by decide))
  have eq := Unpair.LeftProof.sameAdd B.data B.compare (pad plusOne (by decide))
    (Unpair.plusMap u add)
  have E := B.data.basis.env
  have ag : AddAdvance.Agree Δ (two (g x) j) (two (g x) (g z)) 23000 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad (E.refl _) (by decide),pad (E.refl _) (by decide)⟩
    exact ⟨pad eq (by decide),pad (E.symm eq) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact pad (AddSeed.ap h r) (by decide +kernel)

private theorem fromOne (A : Commutative.Facts Γ) (add : Pf Γ (plus x y z) 0)
    (one : Pf Γ (numeralF y 1) 0) : Pf Γ (successor x z) 24096 := by
  rw [numeralF,numeralF] at one
  let L := andF (empty 0) (successor 0 y.succ)
  have u := Values.bind Γ L
  have a : Pf (L :: Γ.map (rename Fin.succ)) L 0 := get List.mem_cons_self
  have p := nextSum (A.map u) (pad (Unpair.plusMap u add) (by decide))
    (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl))
  exact one.exE p (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem readSucc (A : Base Γ) (add : Strong.Pf Γ (plus x y z) 0)
    (one : Strong.Pf Γ (numeralF y 1) (2^225)) :
    Strong.Pf Γ (successor x z) (2^225+24096) := by
  let P := plus x y z
  let Q := numeralF y 1
  have u := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have a := fromOne (x:=x) (y:=y) (z:=z) (A.facts.map u)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b : Strong.Pf (Q :: P :: Γ) (successor x z) 24096 := a.enlarge (by decide) le_rfl
  exact (b.inlineProof (Strong.extra P one)).inlineProof add

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
