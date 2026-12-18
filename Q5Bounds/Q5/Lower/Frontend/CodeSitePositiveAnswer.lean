import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveReadAnswer

/-! # Discharging the numerical witness in the readout

The witness and stack remain in the caller's context when the domain
test is converted to the ambient number assumption.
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
open Row.MP (sat)
open Row.Rejection.Probe
open Source.Forcing.Arithmetic.Test (numeralF)

open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem answer {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (good : Guarded Ω G) (run : AnswerAt Ω G) : Read Ω G := by
  intro n Γ ρ x z p u a ν ext B b nb ez tree
  let q := positive (ρ 6)
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have bad : Pf (r :: Γ) .bot (2^244+2^241+2^238+1+2^235) := by
    refine takeGuard (d:=2^244+2^241+2^238+1) (B.map j) (tree.map j) ?_
    intro l Δ g e w τ c uw ordered live lν nc read hc body
    have k := Force.comp j e
    have h := Force.comp ext k
    have num := good (ρ:=g ∘ ρ) (w:=w) (ν:=g ν) (τ:=τ) (b:=g b) (c:=c)
      h (B.book.map k) uw ordered live lν nc read hc
    let Q := number w
    have i := Force.addContext Δ Q
    have t := Force.comp k i
    have zero := DecoderArithmetic.Values.carry t ez
    rw [Line.rename_num] at zero
    have pr := run (ρ:=g ∘ ρ) (x:=g x) (z:=g z) (p:=g p) (u:=g u) (a:=g a) (ν:=g ν)
      (show Force.extend (id ∘ (g ∘ ρ)) _ _ from Force.comp h i) (B.map t) (g b) (Row.MP.numMap t nb) zero (tree.map t) w τ
      (extra Q uw) (extra Q ordered) (extra Q live) (get List.mem_cons_self) (extra Q body)
    have no := carry e (show Pf (r :: Γ) r 0 from get List.mem_cons_self)
    rw [show r = (positive (ρ 6)).imp .bot from rfl,rename,positiveMap] at no
    exact Strong.ap no (pr.inlineProof num)
  have sz := positiveDepth (ρ 6)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [r,q,price,Strong.K,depth]
  omega
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
