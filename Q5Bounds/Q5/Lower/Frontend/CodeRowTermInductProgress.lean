import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

/-! # A single strong induction for the term relation

The lookup table and the term table remain fixed. Each application of
the induction hypothesis reads an output of the same term table at
the current live stack.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Strong (Pf pad carry)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open GraphKit (depth)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {U T i σ L : Fin n}

def LocalStep : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U T i σ L : Fin n},
    Base Γ → Ground Γ U → Pf Γ (GuardRewrite.Lookup.table L U) 512 →
    Pf Γ (rename (two U T) Line.termsF) 8192 → Pf Γ (.mem σ U) 8192 →
    Pf Γ (number i) 512 → Pf Γ (.all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))) 51 →
    Pf Γ (total T i σ) (2^231)

private theorem testAt (τ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test predicate τ i = total (τ 0) i (τ 1) := rfl

theorem byInduction (st : LocalStep) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ)
    (t : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem σ U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (total T i σ) (2^231+20000) := by
  let τ := Source.Forcing.Decoder.four T σ T σ
  have a : Strong.Progressive Γ predicate τ (2^231) := by
    intro m Δ f j u nu ih
    rw [Strong.beforeAt,testAt] at ih
    rw [testAt]
    have t' := carry j t
    rw [tableMap] at t'
    have h' := carry j h
    rw [Line.rename_comp,SetArithmetic.two_map] at h'
    exact st (A.map j) (G.map j) t' h' (carry j live) nu ih
  refine pad (Strong.withDomain (d:=2^231+16384) G.site.region
    (p:=total T i σ) (by rw [totalSize]; decide) ?_) (by decide)
  intro m Δ f ext X w
  have a' : Strong.Progressive Δ predicate (f ∘ τ) (2^231) := fun j => a (Force.comp ext j)
  have u := a'.induct (G.site.eq.map ext) w (testSize.le.trans (by decide))
     (DecoderArithmetic.Values.closedMap ext paid) (y:=f i) (carry ext ni)
  rw [testAt] at u
  rw [totalMap]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
