import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWitness
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonParse
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositive

/-! # The actual root sentence is the positive shell of an arithmetic body

An accepted root cannot fail the shape comparison. Open the positive
comparison at the very header used by the decoder, so the resulting
syntax certificate and satisfaction proof have one common conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open HistoryAgreement (background)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic (unpair)
open private HistoryAgreement.inputsToHistory
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared
open private Row.Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z a p : Fin n}

theorem recover (B : Input Γ G s x z p u a ν)
    (law : Pf Γ (Order.closed n unpair) (2^225)) (body : Open Γ z a d) :
    Pf Γ .bot (d+2^241+2^240) := by
  refine pad (split (d:=d+2^241+2^234+48+4400) law B.nx ?_) (by omega)
  intro l Δ g j i m tag
  refine combine (d:=d+2^241+2^234+48) (B.map j) tag ?_
  intro t Θ f k b nb pair
  have h := Force.comp j k
  refine load (B.map h) (tag.map k) nb pair ?_
  intro r Ξ o e L test
  have he := Force.comp h e
  have D := B.map he
  have A := D.book.basis
  have C := Row.Rejection.Gate.baseContext A D.book.ground
  refine parse (d:=d) (X:=o (f (g (s 1)))) (w:=o (f (g (s 1)))) (L:=L) (i:=o (f i))
    (u:=o (f (g u))) A C (Row.MP.Tag.mapPair e pair) D.lower (Row.MP.numMap e nb) test ?_
  intro n' Γ' m' j'
  exact body (g:=m' ∘ o ∘ f ∘ g) (Force.comp he j')

def Read (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν → ∀ b, Pf Γ (number b) 0 →
    AddSeed.Pf Γ (numeralF z 0) 0 →
    Row.Rejection.Probe.Logic.Read Γ b b b b (shell .x) a →
    Pf Γ (positive (ρ 6)) (2^244+2^242)

theorem toRead {Ω : List (HF.Formula 1)} (inc : ∀ v ∈ Parse.extras, v ∈ Ω)
    (run : Read Ω G) : Comparison.Read Ω G := by
  intro n Γ ρ x z p u a ν ext B
  let q := positive (ρ 6)
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have law := (Parse.basis inc).2.split.enlarge
      (show AddSeed.K ≤ Strong.K by decide) (show 2^224+347 ≤ 2^225 by decide)
  have t := carry (Force.comp (HistoryAgreement.inputsToHistory (background Ω) G)
    (Force.comp ext j)) law
  rw [Row.Input.liftClosed] at t
  have bad : Pf (r :: Γ) .bot (2^244+2^242+1+2^241+2^240) := by
    refine recover (d:=2^244+2^242+1) (B.map j) t ?_
    intro l Δ g e b nb zero tree
    have k := Force.comp j e
    have good := run (ρ:=g ∘ ρ) (x:=g x) (z:=g z) (p:=g p) (u:=g u)
      (a:=g a) (ν:=g ν) (Force.comp ext k) (B.map k) b nb zero tree
    have no := carry e (show Pf (r :: Γ) r 0 from get List.mem_cons_self)
    rw [show r = (positive (ρ 6)).imp .bot from rfl,rename,positiveMap] at no
    exact Strong.ap no good
  have sz := positiveDepth (ρ 6)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [r,q,price,Strong.K,depth]
  omega
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
