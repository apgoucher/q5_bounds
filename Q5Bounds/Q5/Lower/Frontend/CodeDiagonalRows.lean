import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRowIntro
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel

/-! # Self-matches of members in the condition operator

The low index assumption applies to any syntactic row whose first
component is in the low level. In particular the component need not
already be known to be an ordinal.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Decide

namespace Diagonal
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M L c S D x v τ i y a : Fin n}

open GraphKit.Orders (inLevelF)
open Order.Compose (inOfMem)

def LowIndex (Γ : List (HF.Formula n)) (c S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i, Pf Δ (inLevelF τ (f c)) (2^145) → Pf Δ (swap (f S) τ i i) (2^200)

theorem LowIndex.map (s : LowIndex Γ c S) (i : Force.extend f Γ Δ) :
    LowIndex Δ (f c) (f S) := by
  intro r Θ g j τ i₀ h
  exact s (comp i j) τ i₀ h

theorem lowRowParts (A : CheckRank.Frame Γ c L)
    (mem : Pf Γ (.mem v L) (2^100+1600)) (r : Pf Γ (rowF v τ i y a) 0) :
    Pf Γ (andF (.mem τ L) (.mem a L)) (2^100+8520) := by
  refine openRow (Q:=andF (.mem τ L) (.mem a L)) (e:=2^100+8424)
    r (of_decide_eq_true rfl) ?_
  intro m Δ f z p q row
  have B := A.map z
  have t := components B (v:=f v) (carry z mem) row.root
  have u := components B t.1 row.left
  have w := components B t.2 row.right
  exact u.1.andI w.2 (of_decide_eq_true rfl)

theorem matchLowRow (A : CheckRank.Frame Γ c L)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (fixed : LowIndex Γ c S)
    (h : Pf Γ (law D M L) 0) (mem : Pf Γ (.mem v L) (2^100+1600))
    (r : Pf Γ (rowF v τ i y a) 0) : Pf Γ (rowImage D S v) (2^200+144) := by
  have o := Hit.mk (lowRowParts A mem r) (of_decide_eq_true rfl)
  have grade := inOfMem A.lev o.left.pf
  have u := fixed (selfExtension Γ) τ i (pad grade (by decide))
  exact rowImageIntro h low pair pairs r (pad o.right.pf (by decide)) u

private theorem matchLowMember (A : CheckRank.Frame Γ c L)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (fixed : LowIndex Γ c S) (h : Pf Γ (law D M L) 0)
    (l : Pf Γ (.mem x L) 24) (w : Pf Γ (.mem v x) 0) :
    Pf Γ (member .condition D S v v) (2^200+436) := by
  have d : Pf (isRow v :: Γ) (rowImage D S v) (2^200+336) := by
    have r : Pf (isRow v :: Γ) (isRow v) 0 := get List.mem_cons_self
    refine openFour (Q:=rowImage D S v) (e:=2^200+144)
      r (by rw [rowDepth]; decide) (by rw [rowImageDepth]; decide) ?_
    intro Δ j row
    have z := comp (plusHyp Γ (isRow v)) j
    have k := carry z low
    rw [renSub] at k
    rw [renRowImage]
    exact matchLowRow (A.map z) k (carry z pair) (Graph.carryPair z pairs)
      (LowIndex.map fixed z) (mapLaw z h) (v:=up4 v) (τ:=3) (i:=2) (y:=1) (a:=0)
      (carry z (down A l w)) row
  exact shapeCases (A:=isRow v) (P:=rowImage D S v) (x:=v) A.ground.equality
    (by rw [isRowDepth]; decide) ((depMember .condition D S v v).trans (by decide)) d

/-- The condition premise of `Diagonal.joint`, with the same level,
table and diagonal in all subsequent contexts. -/
theorem rows (A : CheckRank.Frame Γ c L) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (fixed : LowIndex Γ c S) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Pf Δ (law D (f M) (f L)) 0 → SelfMatch Δ .condition D (f S) (f L) := by
  intro m Δ f i D h r Θ g j x v l w
  have z := comp i j
  have k := carry z low
  rw [renSub] at k
  exact pad (matchLowMember (A.map z) k (carry z pair) (Graph.carryPair z pairs)
    (LowIndex.map fixed z) (mapLaw j h) l w) (by decide)

end Diagonal

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
