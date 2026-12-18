import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleStart
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiple

/-! # Induction for the code of a finite set of bits

The length, common multiple and set are parameters in the Separation
test. Only the index up to which the code agrees with the set varies.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

def NextProduct : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {l M H r j : Fin n},
    Base Γ → Pf Γ (number l) 512 → Pf Γ (number M) 512 →
    Pf Γ (number r) 512 → Pf Γ (number j) 512 → Pf Γ (successor r j) 0 →
    Pf Γ (Common l M) 0 → Pf Γ (product l M H r) 0 →
    Pf Γ (product l M H j) (2^232+2^229+1000000)

private theorem evaluate (σ : Fin 4 → Fin n) (r : Fin n) :
    Strong.test productTest σ r = product (σ 0) (σ 1) (σ 2) r := by
  rw [Strong.test,productTest,product.map]
  rfl

private theorem beginProduct (A : Base Γ)
    (ez : Strong.Pf Γ (empty i) 24) (ni : Strong.Pf Γ (number i) 512)
    (p : Pf Γ (.mem x M) 0) (l H : Fin n) :
    Strong.Pf Γ (product l M H i) (2^232+2^229+1010000) := by
  let P := empty i
  let Q := number i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have t := product.start (r:=i) (A.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra Q (extra P p)) l H
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad ((h.inlineProof (Strong.extra P ni)).inlineProof ez) (by decide)

private theorem stepProduct (next : NextProduct) (A : Base Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512) (h : Pf Γ (Common l M) 0)
    (s : Strong.Pf Γ (successor i j) 24)
    (ni : Strong.Pf Γ (number i) 512) (nj : Strong.Pf Γ (number j) 512)
    (u : Strong.Pf Γ (product l M H i) 51) :
    Strong.Pf Γ (product l M H j) (2^232+2^229+1010000) := by
  let P := successor i j
  let N := number i
  let Q := number j
  let R := product l M H i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  have f := Force.comp (Force.addContext (N::P::Γ) Q) (Force.addContext (Q::N::P::Γ) R)
  have t := next (r:=i) (j:=j) (H:=H) (A.map (Force.comp e f))
    (extra R (extra Q (extra N (extra P nl)))) (extra R (extra Q (extra N (extra P nm))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (extra R (extra Q (extra N (extra P h)))) (get List.mem_cons_self)
  have res := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := res.inlineProof (Strong.extra Q (Strong.extra N (Strong.extra P u)))
  have z := w.inlineProof (Strong.extra N (Strong.extra P nj))
  exact Strong.pad ((z.inlineProof (Strong.extra P ni)).inlineProof s) (by decide)

theorem checkedInductionOf (next : NextProduct) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (h : Pf Γ (Common l M) 0) (p : Pf Γ (.mem x M) 0)
    (H r : Fin n) (nr : Strong.Pf Γ (number r) 512) :
    Strong.Pf Γ (product l M H r) (2^232+2^229+2000000) := by
  let σ := Source.Forcing.Decoder.four l M H l
  have a : Strong.Cases Γ productTest σ (2^232+2^229+1010000) :=
    ⟨productDepth.trans (by decide),by
      intro m Δ f e i z ni
      rw [evaluate]
      exact beginProduct (A.map e) z ni (carry e p) (f l) (f H),by
      intro m Δ f e i j s ni nj ih
      rw [evaluate] at ih ⊢
      have u := carry e h
      rw [Common.map] at u
      exact stepProduct (l:=f l) (M:=f M) (H:=f H) next (A.map e) (Values.num e nl) (Values.num e nm) u s ni nj ih⟩
  refine Strong.pad (Strong.withDomain (d:=2^232+2^229+1010648) G.site.region
    (p:=product l M H r) ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (Values.closedMap ext paid)
    (y:=f r) (Strong.carry ext nr)
  rw [evaluate] at u
  rw [product.map]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
