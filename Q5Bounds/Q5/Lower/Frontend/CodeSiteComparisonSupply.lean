import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonForced
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveReadAnswer

/-! # Using an internal numerical table to close the answer branch

The table objects are chosen inside the derivation. Their addresses can
therefore be fresh, and the consumer is proved for all extensions of the
actual input frame. The only numerical facts added on entry are the two
already checked by the input parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open HistoryAgreement (background)
open Row.Rejection.Probe
open Row.MP (sat)

def Delivers (Γ : List (HF.Formula n)) (X x r w : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 2^245 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ L l c M, Answer Δ (g X) (g x) (g r) (g w) L l c M →
      Pf Δ (rename g Q) (2^244)) →
    Pf Γ Q (2^244+2^240)

def Tables (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Delivers Γ (ρ 6) x (ρ 3) w

theorem toAnswer {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (tables : Tables Ω G) : AnswerAt Ω G := by
  intro n Γ ρ x z p u a ν ext B b nb zero tree w τ mw stack live nw ok
  let N := number (ρ 6)
  let R := number (ρ 3)
  let Δ := R :: N :: Γ
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) R)
  have nX : Pf Δ N 0 := get (.tail _ List.mem_cons_self)
  have nr : Pf Δ R 0 := get List.mem_cons_self
  have carryHist := Force.comp ext e
  have table := tables (Q:=positive (ρ 6)) carryHist (B.map e) nX nr b
    (Strong.extra R (Strong.extra N nb)) (AddSeed.extra R (AddSeed.extra N zero))
    (tree.map e) w τ (Strong.extra R (Strong.extra N mw))
    (Strong.extra R (Strong.extra N stack)) (Strong.extra R (Strong.extra N live))
    (Strong.extra R (Strong.extra N nw)) (Strong.extra R (Strong.extra N ok))
  have out : Pf Δ (positive (ρ 6)) (2^244+2^240) := by
    refine table (positiveDepth _) ?_
    intro m Λ g j L l c M ans
    have C := B.map (Force.comp e j)
    rw [positiveMap]
    exact ans.proof C.book.basis (Row.MP.numMap j nX).arithmetic
      C.nx.arithmetic (Row.MP.numMap j nr).arithmetic C.request.arithmetic
  exact pad ((out.inlineProof (Strong.extra N B.book.root)).inlineProof B.book.num) (by decide)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
