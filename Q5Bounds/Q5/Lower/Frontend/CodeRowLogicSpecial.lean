import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialMatrix
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

/-! # Tag 20 and tag 23 from a substitution comparison

The registered term induction test yields an actual value for the
annotation of either row. No hypothesis about the existence of a
substitution value or well-foundedness of the term code is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

private theorem value (e : Force.extend f seeded Γ) (paid : Paid Γ additional) :
    Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232) :=
  Term.totality (lookupBase.map e) (decoderGround.map e) (paid.tests Term.test List.mem_cons_self)
    (Refl.terms e) (carry e liveAssignment) (annotation e)

theorem checked20 (scan : Shared) (h : Transfer additional 20) :
    Pf (numeralF 5 20 :: tableOf (laws additional))
      (Recognize.move (bindSlots 8 (Quantified.matrix 0))) Recognize.budget := by
  refine checkedTagged scan (i:=0) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W b
  exact at20 h e paid test tag b (value e paid)

theorem checked23 (scan : Shared) (h : Transfer additional 23) :
    Pf (numeralF 5 23 :: tableOf (laws additional))
      (Recognize.move (bindSlots 8 (Quantified.matrix 3))) Recognize.budget := by
  refine checkedTagged scan (i:=3) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W b
  exact at23 h e paid test tag b (value e paid)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
