import Q5Bounds.Q5.Lower.Frontend.CodeTransposeStrict
import Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse

/-! # Agreement of all offsets using the registered ordinal comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open Order.Compose (regularAt ordOfReg ordinalDown renCoord)
open GraphKit.Orders (coordinateF)
open Order.Compose.Joint.Ordinals (Inputs)

theorem sameInput (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 0)
    (a : Hit Γ (data q t τ j i β G) 0) (b : Hit Γ (data q t τ k i γ H) 0) :
    Pf Γ (.eq j k) (2^110+56) := by
  have o := ordOfReg (regularAt c)
  have h := I.compare (pad (ordinalDown o (activeRow a).left.pf) (by decide))
    (pad (ordinalDown o (activeRow b).left.pf) (by decide))
  have x := notEarlierKey I.ground.equality I.ext irr law a b
  have y := notEarlierKey I.ground.equality I.ext irr law b a
  exact ap (ap h x) y

theorem injectiveSmall (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ j i) 9200) (b : Pf Γ (offset q t τ k i) 9200) :
    Pf Γ (.eq j k) (2^110+9448) := by
  refine openOffsets (d:=9200+(2^110+56)) a b ?_
  intro m Δ f x β G γ H p r
  have h := carry x c
  rw [renCoord] at h
  let C := coordinateF (f τ)
  have z := I.map (comp x (Force.addContext Δ C))
  have t := sameInput z (.tail _ (x _ irr)) (.tail _ (x _ law))
    (get List.mem_cons_self) (p.under C) (r.under C)
  exact t.inlineProof h

theorem injective (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (c : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ j i) 9200) (b : Pf Γ (offset q t τ k i) 9200) :
    Pf Γ (.eq j k) (2^198) :=
  pad (injectiveSmall I irr law c a b) (by decide)

theorem agreement (I : Inputs Γ) (irr : Order.closed n noSelf ∈ Γ)
    (law : Order.closed n equalAx ∈ Γ) (q t : Fin n) : Agreement Γ q t := by
  intro m Δ f x
  have J := I.map x
  refine ⟨?_, ?_⟩
  · intro τ i j k c a b
    exact single J.ground.equality J.ext (x _ law) c a b
  · intro τ i j k c a b
    exact injective J (x _ irr) (x _ law) c a b

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
