import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveExist

/-! # The comparison at an actual numerical answer

This is the remaining positive search obligation once the existential
has supplied both a witness and the stack in which its body holds.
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

def AnswerAt (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν → ∀ b, Pf Γ (number b) 0 →
    AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Pf Γ (positive (ρ 6)) (2^244+2^241)

def Guarded (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {w ν τ b c : Fin n},
    Force.extend ρ (history (background Ω) G) Γ → Tag.Book Γ G (ρ ∘ Prepared.slots) →
    Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (.mem ν (ρ 0)) 0 → Pf Γ (number c) 0 →
    Logic.Read Γ b b b b guard c → Pf Γ (sat (ρ 0) (ρ 1) c τ) 0 →
    Pf Γ (number w) (2^238)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
