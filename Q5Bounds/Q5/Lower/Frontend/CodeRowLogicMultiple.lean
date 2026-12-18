import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiplePayload
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductProgress

/-! # Common multiple by one Separation instance

The case split and the multiplication step use only the arithmetic
base. The ambient proof supplies induction for the one predicate
"there is a positive common multiple through this index".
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
variable {U : Fin n}

def multipleTest : HF.Formula 5 := existsCommon 0

theorem multipleDepth : depth multipleTest ≤ 250 := existsCommon.size _

theorem multipleDepthSmall : depth multipleTest ≤ 210 := by decide +kernel

private theorem testAt (σ : Fin 4 → Fin n) (l : Fin n) :
    Strong.test multipleTest σ l = existsCommon l := by
  rw [Strong.test,multipleTest,existsCommon.map]
  rfl

private theorem beginMultiple (A : Base Γ)
    (ez : Strong.Pf Γ (empty i) 24) (ni : Strong.Pf Γ (number i) 512) :
    Strong.Pf Γ (existsCommon i) (2^228+3000) := by
  let P := empty i
  let Q := number i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have t := existsCommon.start (i:=i) (A.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad ((h.inlineProof (Strong.extra P ni)).inlineProof ez) (by decide)

private theorem stepMultiple (A : Base Γ) (s : Strong.Pf Γ (successor i j) 24)
    (ni : Strong.Pf Γ (number i) 512) (nj : Strong.Pf Γ (number j) 512)
    (u : Strong.Pf Γ (existsCommon i) 51) :
    Strong.Pf Γ (existsCommon j) (2^228+3000) := by
  let P := successor i j
  let N := number i
  let Q := number j
  let R := existsCommon i
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  have f := Force.comp (Force.addContext (N::P::Γ) Q) (Force.addContext (Q::N::P::Γ) R)
  have t := existsCommon.next (i:=i) (j:=j) (A.map (Force.comp e f))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
  have h := t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := h.inlineProof (Strong.extra Q (Strong.extra N (Strong.extra P u)))
  have z := w.inlineProof (Strong.extra N (Strong.extra P nj))
  exact Strong.pad ((z.inlineProof (Strong.extra P ni)).inlineProof s) (by decide)

theorem multiple (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (nl : Strong.Pf Γ (number l) 512) :
    Strong.Pf Γ (existsCommon l) (2^229) := by
  let σ : Fin 4 → Fin n := fun _ => l
  have a : Strong.Cases Γ multipleTest σ (2^228+3000) :=
    ⟨multipleDepth.trans (by decide),by
      intro m Δ f e i z ni
      rw [testAt]
      exact beginMultiple (A.map e) z ni,by
      intro m Δ f e i j s ni nj ih
      rw [testAt] at ih ⊢
      exact stepMultiple (A.map e) s ni nj ih⟩
  refine Strong.pad (Strong.withDomain (d:=2^228+3648) G.site.region
    (p:=existsCommon l) ((existsCommon.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (Values.closedMap ext paid)
    (y:=f l) (Strong.carry ext nl)
  rw [testAt] at u
  rw [existsCommon.map]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
