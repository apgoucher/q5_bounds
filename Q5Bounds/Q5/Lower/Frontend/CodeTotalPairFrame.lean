import Q5Bounds.Q5.Lower.Frontend.CodeTotalPair
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Opening and rebuilding a pair in the same level

The level at the enclosing regular ordinal supplies all smaller levels.
The two order comparisons with that ordinal are cut into the context,
keeping them available even for a further application to an inner pair. -/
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
variable {l r ν γ δ : Fin n}

theorem citeFact (h : Pf Γ P d) (p : depth P ≤ 1000) (s : depth Q ≤ 4000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

/-- Transitivity supplies usable indices for all smaller levels. -/
theorem byLowerPair (a : Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (ordered l r v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ δ, Pf Δ (.mem γ δ) 24 → Pf Δ (.mem δ (f ν)) 24 →
        Pf Δ (.mem γ (f b)) 24 → Pf Δ (.mem δ (f b)) 24 →
        Order.Compose.Rank.Layer Δ γ → Order.Compose.Rank.Layer Δ δ →
        Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (inLevelF (f r) γ) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1500) := by
  refine pad (byPairRank (Q:=Q) (d:=max d 108+6) a.ground (a.below nb).ordinal h q s ?_)
    (by omega)
  intro m Δ f i γ δ gd dn left right
  have top := a.map i
  have ord := ordOfReg top.reg
  have db := trans ord (t:=f ν) (carry i nb) dn
  have gb := trans ord db gd
  let A := HF.Formula.mem γ (f b)
  let B := HF.Formula.mem δ (f b)
  have u := comp (plusHyp Δ A) (plusHyp (A :: Δ) B)
  have guardG : Pf (B :: A :: Δ) A 24 := get (.tail _ List.mem_cons_self)
  have guardD : Pf (B :: A :: Δ) B 24 := get List.mem_cons_self
  have t := top.map u
  refine pad (citeFact (e:=max 78 d+3) gb (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (citeFact (e:=d) (extra A db) (of_decide_eq_true rfl) (by rw [depth_rename]; exact s) ?_))
    (by omega)
  have iu := comp i u
  exact body iu γ δ (extra B (extra A gd)) (extra B (extra A dn)) guardG guardD
    (t.below guardG) (t.below guardD) (extra B (extra A left)) (extra B (extra A right))

/-- Reuse the same two intermediate levels for a new ordered pair. -/
theorem byNewPair (pairs : Order.pairLaw n ∈ Γ)
    (lo : Order.Compose.Rank.Layer Γ γ) (mid : Order.Compose.Rank.Layer Γ δ) (hi : Order.Compose.Rank.Layer Γ ν)
    (gd : Pf Γ (.mem γ δ) 24) (dn : Pf Γ (.mem δ ν) 24)
    (left : Pf Γ (inLevelF l γ) 24) (right : Pf Γ (inLevelF r γ) 24)
    (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (ordered (f l) (f r) v) 24 → Pf Δ (inLevelF v (f ν)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1600) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^100)+1450) (Order.makePairs pairs l r)
    (of_decide_eq_true rfl) (s.trans (by decide)) ?_) (by omega)
  intro Δ i p
  have z : Hit Δ (ordered l.succ r.succ 0) 48 := ⟨pad p (by decide),of_decide_eq_true rfl⟩
  have inside := Order.Compose.Rank.pairRank (lo.map i) (mid.map i) (hi.map i) (carry i gd) (carry i dn) z
    (Order.Compose.Rank.carryIn i left) (Order.Compose.Rank.carryIn i right)
  let A := inLevelF 0 ν.succ
  have iu := comp i (plusHyp Δ A)
  refine pad (citeFact (e:=d) inside ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact s) ?_) (by omega)
  exact body iu 0 (extra A (pad p (by decide))) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
