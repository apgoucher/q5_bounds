import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankTag
import Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

/-! # Moving an index at a fixed level

For ((τ,i),(y,a)) in Vν, open the two rank drops of the outer pair
to get a common level Vγ for its two components. Treat their lower
bounds independently. In the left component τ and i are together in
Vρ. A chosen j either equals i or belongs to τ, so equality or
transitivity places j in Vρ. In the right component the recursive
entry for a at Vσ supplies its replacement in Vσ, since σ ∈ γ ∈ ν.
Pairing twice along the original rank bounds rebuilds the new row in
Vν. This requires neither a valid condition nor a limit assumption on
ν. If the input has no syntactic row description, use the input itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Hit Goal done)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Decide
open Q5Bounds.Choice.SetForcing.Term (rowF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Total
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S M b ν γ δ ρ σ τ i j a u v w x y p q : Fin n}
    {Q : HF.Formula n}

private theorem keepLevel (k : Order.Compose.Rank.Layer Γ ρ) (l : Pf Γ (inLevelF i ρ) 24) :
    Pf (.eq i j :: Γ) (inLevelF j ρ) 6004 := by
  let A := HF.Formula.eq i j
  have E := k.ground.equality.push A
  have e : Pf (A :: Γ) A 0 := get List.mem_cons_self
  exact cite (E.symm e) (of_decide_eq_true rfl) ((dep_in ..).trans (by decide))
    (CheckRank.move E (extra A l))

theorem swapRank (s : Swaps Γ S) (k : Order.Compose.Rank.Layer Γ ρ)
    (t : Pf Γ (inLevelF τ ρ) 24) (l : Pf Γ (inLevelF i ρ) 24)
    (h : Pf Γ (swap S τ i j) 0) : Pf Γ (inLevelF j ρ) (2^200+20) := by
  let B := HF.Formula.mem j τ
  have r : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have u := s.bound (τ:=τ) (i:=i) (j:=j) (pad h (by decide))
  have v := NameChild.down (k.ground.push B) (extra B k.ordinal) (extra B t) r
  exact Graph.casesOr (Hit.mk u (of_decide_eq_true rfl)) ((dep_in ..).trans (by decide))
    (keepLevel k l) v

/-- Select the new index and retain its rank for rebuilding the left pair. -/
theorem byIndex (s : Swaps Γ S) (k : Order.Compose.Rank.Layer Γ ρ)
    (t : Pf Γ (inLevelF τ ρ) 24) (l : Pf Γ (inLevelF i ρ) 24) (sz : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (inLevelF j (f ρ)) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^200)+80) := by
  refine pad (openAt (Q:=Q) (e:=max d (2^200)+25) (s.total τ i)
    ((Switch.swapSmall ..).trans (by decide)) (sz.trans (by decide)) ?_) (by omega)
  intro Θ g h
  have z := swapRank (s.map g) (k.map g) (Order.Compose.Rank.carryIn g t) (Order.Compose.Rank.carryIn g l) (j:=0) h
  refine pad (cite (e:=d) z ((dep_in ..).trans (by decide))
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  exact body (comp g (plusHyp Θ (inLevelF 0 ρ.succ))) 0 (extra _ h) (get List.mem_cons_self)

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
