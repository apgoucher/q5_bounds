import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuant

/-! # Semantic prerequisites for a table of comparison rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

namespace Mode

def Stable (μ : Mode n) (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) : Prop :=
  match μ with
  | .subst .. | .one .. => True
  | .inst _ insert x _ _ =>
    Alignment.Stationary Γ insert (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x

def cap (μ : Mode n) : Nat :=
  match μ with
  | .subst .. | .one .. => 2^237
  | .inst .. => remainingPrice

@[simp] theorem cap_lift (g : Fin n → Fin u) (μ : Mode n) : (μ.lift g).cap = μ.cap := by
  cases μ <;> rfl

theorem Stable.map (s : μ.Stable Γ ρ) (e : Force.extend g Γ Δ) :
    (μ.lift g).Stable Δ (g ∘ ρ) := by
  cases μ with
  | subst | one => trivial
  | inst _ insert x _ _ =>
    exact Alignment.Stationary.map (insert:=insert) (x:=x)
      (U:=ρ (site 2)) (T:=ρ (site 4)) (D:=ρ (site 3)) s e

theorem Stable.keep {Δ : List (HF.Formula n)} (s : μ.Stable Γ ρ) (e : Force.extend id Γ Δ) :
    μ.Stable Δ ρ := by
  have h := s.map e
  rw [Mode.liftId] at h
  exact h

end Mode

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
