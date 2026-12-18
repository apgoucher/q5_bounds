import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartial
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumeric
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # From pointwise answers at the extended stacks to one common table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap)
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Decoder (four)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

attribute [local irreducible] combined Rest.rest

private theorem row (p : Pf Γ (pairF i a r) 0) (entry : Pf Γ (.mem u W) 0)
    (idx : Pf Γ (index 1 u y r b) 0) : Pf Γ (child W y a i b) 72 := by
  have sub : Fits Γ (entryF 1 W y r b) 36 := by
    unfold entryF
    apply Fits.some u
    rw [Line.rename_and,indexMap,rename]
    exact (done entry).and (done idx)
  have t : Fits Γ (child W y a i b) 72 := by
    unfold Rest.child
    apply Fits.some r
    rw [Line.rename_and,Line.rename_pair,entryMap]
    exact (done p).and sub
  exact t ((childSize ..).trans (by decide))

theorem canChild (p : Pf Γ (pairF i a r) 0)
    (src : Pf Γ (CanHit (combined Rest.rest) 1 y r b) d) :
    Pf Γ (packet false y a i b) (d+1000) := by
  refine pad (takeBoth (d:=800) src
    ((canHitSize (sizeGood.trans (by decide)) (by decide : 1 ≤ 1) ..).trans (by decide))
    ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro Δ g h addr
  rw [packetMap]
  refine pad (takeBoth (d:=500) h ((canSize (sizeGood.trans (by decide)) ..).trans (by decide))
    ((packetSize ..).trans (by decide)) ?_) (by decide)
  intro Θ f m out
  rw [packetMap]
  have q := carry (Force.comp g f) p
  have u := carry f addr
  rw [Line.rename_pair] at q
  rw [indexMap] at u
  have z := row q m u
  have room : price (andF (finite (0 : Fin (n+2))) (accepts (combined Rest.rest) 0)) ≤ K := by
    have sm : depth (finite (0 : Fin (n+2))) ≤ 100 := of_decide_eq_true rfl
    have gd := sizeGood
    apply fit
    rw [depth_and,accepts,depth_rename]
    omega
  exact pad (pack (many:=false) (i:=i.succ.succ) (a:=a.succ.succ) (y:=y.succ.succ)
    (b:=b.succ.succ) (out.left room) (out.right room) z) (by decide)

/-- Answers are requested only for real members of the bound. The input
stack code is the numerical pair of this member and the given stack. -/
theorem fromHits (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (domain : Strong.Domain Γ A)
    (subset : Pf Γ (Strong.subset test A (four y a u b)) e)
    (nu : Pf Γ (number u) 512) (na : AddSeed.Pf Γ (number a) 512)
    (point : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      AddSeed.Pf Δ (number r) 0 → AddSeed.Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (CanHit (combined Rest.rest) 1 (f y) r (f b)) d) :
    Pf Γ (packet true y a u b) (max e (max d (2^225))+16000) := by
  refine pad (full (d:=d+4500) h paid domain subset nu ?_) (by omega)
  intro m Δ f ext i ni lt
  have v := (h.basis.map ext).facts.data.pairAt (AddSeed.pad ni (by decide))
    (DecoderArithmetic.Values.num ext na)
  rw [DecoderArithmetic.Values.value,DecoderArithmetic.Values.asPair] at v
  have val := v.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  refine pad (takeBoth (Q:=packet false (f y) (f a) i (f b)) (d:=d+1000)
    val (by rw [depth_ex,depth_and,AddAdvance.numDepth,Row.MP.Tag.size]; decide)
    ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro Θ g nr pr
  rw [packetMap]
  have ans := point (Force.comp ext g) i.succ 0 (DecoderArithmetic.Values.num g ni)
    (DecoderArithmetic.Values.carry g lt) nr.arithmetic pr.arithmetic
  exact canChild pr ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
