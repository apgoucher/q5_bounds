import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmallCore
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailPairs

/-! # Bounds for the witnesses of the line and its operand pair

The proof opens the compiled shape in the context supplied by the
native decoder. Its intermediate pair is the operand of the outer
pair, so two applications of the same bound suffice. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {L i x y z h k v r : Fin n}

open Strong (Pf pad)
open MP.Witness.Reach (num)

theorem smallFork (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (sv : Small Γ L v (2^230)) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (h : Pf Γ (Native.pair v x y) 0) : Small Γ L x (2^233) ∧ Small Γ L y (2^233) := by
  have b := pairSmall A nL sv nx (nativePair A h)
  exact ⟨b.1.raise (by decide),⟨pad ny (by decide),pad b.2.lt (by decide)⟩⟩

private theorem treeSlot (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (si : Small Γ L i 0) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) (slot : z = h ∨ z = k ∨ z = v) :
    Pf Γ (Probe.ltAt z L) (2^230) := by
  refine pad (nativeTree (Q:=Probe.ltAt z L) (d:=2^227) A s
    (Strong.room ((Probe.ltSize ..).trans (by decide))) ?_) (by decide)
  intro m Δ f j t _ inner outer
  rw [Probe.ltAtMap]
  have B := A.map j
  have l := Values.num j nL
  have top := pairSmall B l (si.map j) (num j nh) outer
  have branch := pairSmall B l top.2 (num j nk) inner
  rcases slot with rfl | rfl | rfl
  · exact pad top.1.lt (by decide)
  · exact pad branch.1.lt (by decide)
  exact pad branch.2.lt (by decide)

theorem smallTree (A : Base Γ) (nL : AddSeed.Pf Γ (number L) 0)
    (si : Small Γ L i 0) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (nv : Pf Γ (number v) 0) (s : Pf Γ (Recognize.shape i h k v) 0) :
    Small Γ L h (2^230) ∧ Small Γ L k (2^230) ∧ Small Γ L v (2^230) :=
  ⟨⟨pad nh (by decide),treeSlot A nL si nh nk s (.inl rfl)⟩,
   ⟨pad nk (by decide),treeSlot A nL si nh nk s (.inr (.inl rfl))⟩,
   ⟨pad nv (by decide),treeSlot A nL si nh nk s (.inr (.inr rfl))⟩⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
