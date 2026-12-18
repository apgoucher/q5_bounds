import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

/-! # Children of bounded answer tables fit the search window

The actual row address dominates the output, with three possibly
nonstrict projections. Hence a witness supplied by a child always fits
in a bounded existential, even when the row address is zero.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Probe (ltAt ltAtMap ltSize)

theorem smallRight (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (sz : Small Γ L z d) (nx : Pf Γ (number x) e) (p : Pf Γ (pairF x y z) 24) :
    Small Γ L y (e+(max d 24 + 2^225)) := by
  let N := number x
  let i := Force.addContext Γ N
  have v := Trail.pairSmall (x:=x) (y:=y) (z:=z) (A.map i) (AddSeed.extra N nL)
    (sz.map i) (get List.mem_cons_self) (extra N p)
  exact ⟨v.2.num.inlineProof nx,v.2.lt.inlineProof nx⟩

theorem Frame.smallIndex (B : Frame Γ good W L l M v c t f)
    (ni : AddSeed.Pf Γ (number i) 0) (hit : Pf Γ (.mem i W) 0) :
    Small Γ L i (2^221) := by
  let P := HF.Formula.mem i l
  let Q := HF.Formula.mem i L
  have f' := (B.base.map (Force.addContext Γ P)).facts
  have step := DecoderArithmetic.Difference.trans (x:=i) f'.data f'.difference
    (AddSeed.extra P (AddSeed.pad B.ready.nl (by decide))) (AddSeed.extra P (AddSeed.pad B.nL (by decide)))
    (AddSeed.get List.mem_cons_self) (AddSeed.pad (AddSeed.extra P B.ll) (by decide))
  have low := B.ready.low (AddSeed.pad ni (by decide)) hit
  have emit := Probe.ltFrom (B.base.facts.map (Force.addContext Γ Q))
    (AddSeed.pad (AddSeed.extra Q ni) (by decide)) (AddSeed.pad (AddSeed.extra Q B.nL) (by decide))
    (AddSeed.get List.mem_cons_self)
  have u := (step.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof low
  have t := (emit.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof u
  exact ⟨ni.enlarge (by decide) (by decide),pad t (by decide)⟩

private theorem smallLabel (A : Base Γ) (hk : k ≤ 1)
    (hh : Pf Γ (numeralF h k) 24) : Pf Γ (number h) 1000 := by
  let P := numeralF h k
  have i := Force.addContext Γ P
  have r := Probe.literalNumber (x:=h) (A.map i).facts (show k ≤ 31 by omega)
    (AddSeed.get List.mem_cons_self)
  exact pad ((r.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof hh) (by omega)

theorem Frame.smallOutput (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (nx : Pf Γ (number x) 512) (na : Pf Γ (number a) 512)
    (src : Pf Γ (entryF k W x a b) d) :
    Small Γ L b (d+2^227) := by
  have s := ltSize b L
  have cost : depth (andF (number b) (ltAt b L)) ≤ 2000 := by
    rw [depth_and,AddAdvance.numDepth]
    omega
  have K' := fit (cost.trans (by decide))
  have r : Pf Γ (andF (number b) (ltAt b L)) (d+2^227-100) := by
    refine pad (withEntry (d:=2^227-10000) hk src cost ?_) (by omega)
    intro o Δ g e i h r w ni hit addr
    let B' := B.map e
    have si := B'.smallIndex ni hit
    have sr := smallRight B'.base B'.nL si (smallLabel B'.base hk addr.label) addr.outer
    have sw := smallRight B'.base B'.nL sr (Row.MP.numMap e nx) addr.middle
    have sb := smallRight B'.base B'.nL sw (Row.MP.numMap e na) addr.inner
    rw [Line.rename_and,Line.rename_number,ltAtMap]
    exact pad (sb.num.andI sb.lt (fit (by rw [depth_and,AddAdvance.numDepth];have t := ltSize (g b) (g L);omega))) (by decide)
  exact ⟨pad (r.left K') (by omega),pad (r.right K') (by omega)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
