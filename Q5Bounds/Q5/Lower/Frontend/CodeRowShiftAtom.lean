import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBoth
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw

/-! # Lifting both term comparisons to atomic agreement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)

variable {j k : Nat} {u v w y : Fin n}

open Rejection.Probe.Logic.Special.Alignment (Atomic)
variable {op : Nat} {ρ : Fin 6 → Fin n} {p q h w : Fin n}

theorem pairedAtomic (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i p) (right : Atomic Γ op b q w)
    (first : Pf Γ (pairedTerms head (ρ 2) (ρ 4) (ρ 3) N z i q) d)
    (second : Pf Γ (pairedTerms head (ρ 2) (ρ 4) (ρ 3) N z p w) d) :
    Pf Γ (matching head true (ρ 2) (ρ 4) (ρ 3) N z a b) (max d (2^232)+9100) := by
  refine matchingIntro (d:=max d (2^232)+9090) ?_
  intro m Δ g e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have p₀ := carry e first
  have p₁ := carry e second
  rw [pairedTermsMap] at p₀ p₁
  obtain ⟨v,r₀⟩ := pairedUse p₀ c
  obtain ⟨v',r₁⟩ := pairedUse p₁ c
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    (pad l (by decide)) (pad r (by decide)) hk (left.map e) (right.map e) v r₀ v' r₁) (by omega)

theorem scannedAtomic (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i p) (right : Atomic Γ op b q w)
    (first : Pf Γ (scannedBoth head (ρ 2) (ρ 4) (ρ 3) N z i q) d)
    (second : Pf Γ (scannedBoth head (ρ 2) (ρ 4) (ρ 3) N z p w) d) :
    Pf Γ (scanned head true (ρ 2) (ρ 4) (ρ 3) N z a b) (max d (2^232)+9100) := by
  cases head
  · exact pairedAtomic (head:=false) A G B hk right left first second
  exact pairedAtomic (head:=true) A G B hk left right first second

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
