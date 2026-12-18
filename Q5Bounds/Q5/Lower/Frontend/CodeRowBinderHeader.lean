import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReportHeader
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBase

/-! # Reading the header in a binder row

The header and node shape occur in every row. The numeral for
universal introduction needs the extra equality in that branch.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open MP.Witness.Mismatch (index short indexMap)
open private MP.Witness.Mismatch.fromHeader
  from Q5Bounds.Q5.Lower.Frontend.CodeRowMPReportHeader

open AddSeed (Pf pad) in
open DecoderArithmetic.Values (carry) in
private theorem headerFromFields {Γ : List (HF.Formula 17)} (A : Base Γ)
    (l : Pf Γ (Recognize.shape 11 6 5 4) 0) (h : Pf Γ (pairAt head 11 10) 0) :
    Pf Γ (index 6 10) (2^227) := by
  let p : HF.Formula 22 := andF (.eq 1 10) (andF (.eq 0 9) (pairF 1 0 2))
  let q : HF.Formula 20 := andF (.eq 1 9) (andF (ex (ex p)) (pairF 1 0 2))
  change Pf Γ (ex (andF (.eq 0 12) (ex (ex q)))) 0 at l
  refine pad (Probe.read (T:=index 6 10) (e:=2^226+200) l (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f eq w
  rw [indexMap]
  refine pad (openTwo (T:=index 7 11) (e:=2^226) w (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω i le _ t
  have k := Force.comp f i
  have H := carry k h
  rw [Children.renamePairAt] at H
  have B := A.map k
  have S := pairChange (x:=1) (y:=0) (z:=2) (i:=9) (j:=0) (w:=14) B le
    (pad (B.facts.data.basis.env.refl 0) (by decide)) (carry i eq) t
  rw [indexMap]
  exact MP.Witness.Mismatch.fromHeader B (pad S (by decide)) H

open Strong (Pf get extra pad carry)

theorem decoderHeader : Pf seeded (index 6 10) (2^229) := by
  let Ξ := rowOf lookupLaws
  let S : HF.Formula 17 := Recognize.shape 11 6 5 4
  let H : HF.Formula 17 := pairAt head 11 10
  have e := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry e (Row.details Ξ).header
  rw [Children.renamePairAt] at h
  let u := Force.comp (Force.addContext seeded S) (Force.addContext (S :: seeded) H)
  have p := headerFromFields (lookupBase.map u) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have b := p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have s : Pf seeded S 96 := extra _ (Recognize.numbers Ξ).node
  exact pad ((b.inlineProof (extra S (extra _ h))).inlineProof s) (by decide)

theorem tagAt29 : Pf (Unary.initial 2) (numeralF 5 29) (2^224) := by
  have w := Recognize.numbers (rowOf registered)
  have j := Recognize.nextNumeral (by decide) w.base w.ab
  have m := Input.membership (Unary.data 2).1.eq
  have e : Pf (Unary.initial 2) (.eq 5 2) 132 := get (.tail _ List.mem_cons_self)
  exact pad (Recognize.moveNumber (i:=29) (by decide) (pad m (by decide)) e
    (extra _ (extra _ j))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
