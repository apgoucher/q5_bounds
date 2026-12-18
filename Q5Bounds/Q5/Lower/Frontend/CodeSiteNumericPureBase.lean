import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableStack
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackValue
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush

/-! # Alignment of emitted indices with objects on the assignment stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

def Aligned (Γ : List (HF.Formula n)) (U T τ : Fin n)
    (η : Nat → Fin n) (ρ : Fin k → E) (μ : Fin k → Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i j, Value Δ (f U) (f ∘ η) (ρ i) j →
    Pf Δ (variableValue (f U) (f T) (f τ) j (f (μ i))) d

theorem Aligned.map (a : Aligned Γ U T τ η ρ μ d) (e : Force.extend g Γ Δ) :
    Aligned Δ (g U) (g T) (g τ) (g ∘ η) ρ (g ∘ μ) d :=
  fun i => a (Force.comp e i)

theorem Aligned.raise (a : Aligned Γ U T τ η ρ μ d) (h : d ≤ e) :
    Aligned Γ U T τ η ρ μ e := fun r i j v => pad (a r i j v) h

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

theorem valueOfTriple (B : Tag.Supplied Γ G s Λ)
    (nc : Pf Γ (number c) 0) (tag : Pf Γ (tagged 0 c i) 0)
    (t : Pf Γ (tripleF (s 4) c τ y) d) :
    Pf Γ (variableValue (s 2) (s 4) τ i y) (d+3200) := by
  let P := tripleF (s 4) c τ y
  have out := valueIntro (pad (extra P (Least.liveNum B.ground nc)) (by decide))
    (pad (extra P nc) (by decide)) (pad (extra P tag) (by decide))
    (pad (get (Γ:=P::Γ) (d:=0) List.mem_cons_self) (by decide))
  exact out.inlineProof t

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
