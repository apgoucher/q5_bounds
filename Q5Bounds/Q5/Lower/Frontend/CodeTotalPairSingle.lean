import Q5Bounds.Q5.Lower.Frontend.CodeTotalPairFrame

/-! # Changing a singleton label without changing the level

When a label contains a single condition, its image uses the level
where that condition actually occurs. Both the old and new conditions
therefore fit the same lower bound for members of the label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (trans ordOfReg Hit)
open Decide.CheckRank (Frame)
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
variable {l ν γ : Fin n}

theorem byLowerSingleton (a : Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (doubleton l l v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ, Pf Δ (.mem γ (f ν)) 24 → Pf Δ (.mem γ (f b)) 24 →
        Order.Compose.Rank.Layer Δ γ → Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1500) := by
  refine pad (byLower (Q:=Q) (a:=max d 81+6) a.ground (a.below nb).ordinal h s ?_) (by omega)
  intro m Δ f i γ gn z
  have top := a.map i
  have gb := trans (ordOfReg top.reg) (t:=f ν) (carry i nb) gn
  have one := atBound z (y:=f l) (carry i (a.ground.equality.leftMem q))
  let A := HF.Formula.mem γ (f b)
  let B := inLevelF (f l) γ
  have u := comp (plusHyp Δ A) (plusHyp (A :: Δ) B)
  have guardG : Pf (B :: A :: Δ) A 24 := get (.tail _ List.mem_cons_self)
  have t := top.map u
  refine pad (citeFact (e:=max 81 d+3) gb (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (citeFact (e:=d) (extra A one) ((dep_in ..).trans (by decide))
      (by rw [depth_rename]; exact s) ?_)) (by omega)
  have iu := comp i u
  exact body iu γ (extra B (extra A gn)) guardG (t.below guardG) (get List.mem_cons_self)

theorem byNewSingleton (pairs : Order.pairLaw n ∈ Γ)
    (lo : Order.Compose.Rank.Layer Γ γ) (hi : Order.Compose.Rank.Layer Γ ν)
    (gn : Pf Γ (.mem γ ν) 24) (left : Pf Γ (inLevelF l γ) 24)
    (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (doubleton (f l) (f l) v) 24 → Pf Δ (inLevelF v (f ν)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1600) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^100)+1450) (Order.make pairs l l)
    (of_decide_eq_true rfl) (s.trans (by decide)) ?_) (by omega)
  intro Δ i p
  have inside := Order.Compose.Rank.doubleRank (lo.map i) (hi.map i) (carry i gn) (pad p (by decide))
    (Order.Compose.Rank.carryIn i left) (Order.Compose.Rank.carryIn i left)
  let A := inLevelF 0 ν.succ
  have iu := comp i (plusHyp Δ A)
  refine pad (citeFact (e:=d) inside ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact s) ?_) (by omega)
  exact body iu 0 (extra A (pad p (by decide))) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
