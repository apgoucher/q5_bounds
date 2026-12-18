import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialCan

/-! # Prefix induction for pointwise answers

Separate the indices that admit a single table for all earlier children.
The four slots hold the formula, stack, bound and truth value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry)
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
  {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {y a u b : Fin n}

attribute [local irreducible] combined Rest.rest

theorem withHits (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (prefixes : RawSeparate.sepF test ∈ Λ)
    (na : AddSeed.Pf Γ (number a) 512) (nu : Pf Γ (number u) 512)
    (point : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i r, AddSeed.Pf Δ (number i) 0 → AddSeed.Pf Δ (.mem i (f u)) 0 →
      AddSeed.Pf Δ (number r) 0 → AddSeed.Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (CanHit (combined Rest.rest) 1 (f y) r (f b)) d) :
    Pf Γ (packet true y a u b) (max d (2^235)+20000) := by
  refine pad (Strong.withDomain (d:=max d (2^235)+17000) h.ground.site.region
    (p:=packet true y a u b) ((packetSize ..).trans (by decide)) ?_) (by omega)
  intro m Δ g ext A domain
  rw [packetMap]
  have na' := DecoderArithmetic.Values.num ext na
  have sub := Strong.separate ((h.map ext).laws _ prefixes) (testSize.trans (by decide))
    A (four (g y) (g a) (g u) (g b))
  exact pad (fromHits (d:=d) (h.map ext) paid domain sub (carry ext nu) na'
    (fun j => point (Force.comp ext j))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
