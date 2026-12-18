import Q5Bounds.Q5.Lower.Frontend.CodeTotalRowSwap
import Q5Bounds.Q5.Lower.Frontend.CodeTotalPairFrame
import Q5Bounds.Q5.Lower.Frontend.CodeTotalNameBase
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag

/-! # Rebuilding the two parts of a condition row

The left half uses the transposition at τ. The right half uses a
recursive value for a at a level strictly below γ. No comparison
between the two inner bounds is needed.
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

theorem byLeftRow (k : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (l : Pf Γ (inLevelF p γ) 24) (r : Pf Γ (ordered τ i p) 48) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j x, Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (ordered (f τ) j x) 24 →
        Pf Δ (inLevelF x (f γ)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^200)+3200) := by
  refine pad (byLowerPair (Q:=Q) (d:=max d (2^200)+1680) k gb l r
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f c ρ δ rd dg _ _ lo mid ht hi
  refine pad (byIndex (Q:=rename f Q) (d:=max d (2^100)+1600) (s.map c) lo ht hi
    (by rw [depth_rename]; exact sz.trans (by decide)) ?_) (by omega)
  intro m' Θ g z j h hj
  rw [Line.rename_comp]
  have cz := comp c z
  refine byNewPair (Q:=rename (g ∘ f) Q) (d:=d) (Graph.carryPair cz pairs)
    (lo.map z) (mid.map z) ((k.below gb).map cz) (carry z rd) (carry z dg)
    (Order.Compose.Rank.carryIn z ht) hj (by rw [depth_rename]; exact sz.trans (by decide)) ?_
  intro m'' Λ u t x hx xt
  rw [Line.rename_comp]
  exact body (comp cz t) (u j) x (carry t h) hx xt

theorem byRightRow (k : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recF : Below Γ F ν)
    (hiν : Order.Compose.Rank.Layer Γ ν) (gn : Pf Γ (.mem γ ν) 190)
    (l : Pf Γ (inLevelF p γ) 24) (r : Pf Γ (ordered y a p) 48) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u x, Pf Δ (entry (f F) (f a) u) 24 → Pf Δ (ordered (f y) u x) 24 →
        Pf Δ (inLevelF x (f γ)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^190)+3200) := by
  refine pad (byLowerPair (Q:=Q) (d:=max d (2^190)+1680) k gb l r
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f c σ δ sd dg _ _ lo mid ht hi
  have sg := Order.Compose.trans (((k.below gb).map c).ordinal) dg sd
  have sn := Order.Compose.trans (hiν.map c).ordinal (t:=f γ) (carry c gn) sg
  have z := recF c σ (f a) (pad sn (by decide)) (pad hi (by decide))
  refine pad (byValue (Q:=rename f Q) (d:=max d (2^100)+1600) z
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  intro m' Θ g i u hu h
  rw [Line.rename_comp]
  have ci := comp c i
  refine byNewPair (Q:=rename (g ∘ f) Q) (d:=d) (Graph.carryPair ci pairs)
    (lo.map i) (mid.map i) ((k.below gb).map ci) (carry i sd) (carry i dg)
    (Order.Compose.Rank.carryIn i ht) hu (by rw [depth_rename]; exact sz.trans (by decide)) ?_
  intro m'' Λ j t x hx xt
  rw [Line.rename_comp]
  exact body (comp ci t) (j u) x (carry t h) hx xt

open private Reverse.repack Reverse.matchesRow from Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

theorem assembleRow (l : Pf Γ (ordered τ j p) 24) (r : Pf Γ (ordered y u q) 24)
    (z : Pf Γ (ordered p q w) 24) : Pf Γ (rowF w τ j y u) 96 := by
  have h : Goal Γ (rowF w τ j y u) 96 := by
    unfold rowF
    refine Goal.witness p (d:=84) ?_
    rw [Line.rename_ex]
    refine Goal.witness q (d:=72) ?_
    exact (done l).leftRight ((done r).leftRight (done z))
  exact h ((rowDepth ..).le.trans (by decide))

theorem newRowMember (src : Pf Γ (rowF v τ i y a) 0)
    (h : Pf Γ (swap S τ i j) 0) (e : Pf Γ (entry F a u) 24)
    (l : Pf Γ (ordered τ j p) 24) (r : Pf Γ (ordered y u q) 24)
    (z : Pf Γ (ordered p q w) 24) : Pf Γ (member .condition F S v w) 232 := by
  have target := assembleRow l r z
  have m : Goal Γ (rowMatch F S v w τ i y a j u) 144 :=
    (done src).leftRight ((done target).leftRight ((done h).leftRight (done e)))
  have out := Reverse.repack (τ:=τ) (i:=i) (y:=y) (a:=a) (j:=j) (b:=u)
    (m ((rowMatchDepth ..).le.trans (by decide)))
  exact Switch.left (A:=Reverse.matchesRow F S v w) (B:=unchanged (isRow v) v w) out
    ((depMember .condition F S v w).trans (by decide))

theorem fixedNonrow (E : Order.EqEnv Γ) (h : Pf Γ (Force.N (isRow v)) 0) :
    Pf Γ (member .condition F S v v) 28 :=
  retainShape (Q:=Reverse.matchesRow F S v v) E v h ((depMember .condition F S v v).trans (by decide))

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
