import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPairs
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # The permutation associated to a partial matching

All cases are set-language deductions. An index outside the matching
is fixed even when the input is not a syntactically valid coordinate. -/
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
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

/-- Quantify over new slots and hypotheses, so the matching can be read
at arbitrary indices of a member of the set being transformed. -/
structure Swaps (Γ : List (HF.Formula n)) (S : Fin n) : Prop where
  eq : Order.EqEnv Γ
  single : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {τ i j k}, Pf Δ (incident (f S) τ i j) 0 → Pf Δ (incident (f S) τ i k) 0 →
      Pf Δ (.eq j k) (2^199)
  below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {τ i j}, Pf Δ (incident (f S) τ i j) 0 → Pf Δ (.mem j τ) (2^199)

theorem Swaps.map (a : Swaps Γ S) (h : Force.extend f Γ Δ) : Swaps Δ (f S) :=
  ⟨a.eq.map h,fun r => a.single (comp h r),fun r => a.below (comp h r)⟩

namespace Switch

def moved (S τ i : Fin n) := ex (incident S.succ τ.succ i.succ 0)
def fixed (S τ i j : Fin n) := andF (.eq i j) (N (moved S τ i))

theorem orDepth (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

theorem tripleDepth (S τ i j : Fin n) : depth (tripleF S τ i j) = 30 := rfl

theorem incidentDepth (S τ i j : Fin n) : depth (incident S τ i j) = 32 := by
  simp only [incident,orDepth,tripleDepth]
  rfl

theorem movedDepth (S τ i : Fin n) : depth (moved S τ i) = 35 := by
  simp only [moved,depth_ex,incidentDepth]

theorem fixedDepth (S τ i j : Fin n) : depth (fixed S τ i j) = 39 := by
  simp only [fixed,depth_and,depth,movedDepth]
  rfl

theorem swapDepth (S τ i j : Fin n) : depth (swap S τ i j) = 40 := by
  change depth (orF (incident S τ i j) (fixed S τ i j)) = _
  simp only [orDepth,incidentDepth,fixedDepth]
  rfl

theorem incSmall (S τ i j : Fin n) : depth (incident S τ i j) ≤ 430 :=
  (incidentDepth S τ i j).le.trans (by decide)

theorem swapSmall (S τ i j : Fin n) : depth (swap S τ i j) ≤ 430 :=
  (swapDepth S τ i j).le.trans (by decide)

theorem movSmall (S τ i : Fin n) : depth (moved S τ i) ≤ 430 :=
  (movedDepth S τ i).le.trans (by decide)

theorem fixSmall (S τ i j : Fin n) : depth (fixed S τ i j) ≤ 430 :=
  (fixedDepth S τ i j).le.trans (by decide)

theorem left (a : Pf Γ A d) (s : depth (orF A B) ≤ 430) :
    Pf Γ (orF A B) (d+16) := by
  have b : Pf (N A :: Γ) (N A) 0 := get List.mem_cons_self
  change depth ((N A).imp B) ≤ 430 at s
  apply (extra (N B) (ap b (extra (N A) a))).impI.classical.impI.enlarge
  · simp only [price,depth,K] at s ⊢; omega
  · omega

theorem right (a : Pf Γ B d) (s : depth (orF A B) ≤ 430) :
    Pf Γ (orF A B) (d+2) := by
  apply (extra (N A) a).impI.enlarge (max_le le_rfl (Order.fits s)) le_rfl

theorem fromFalse (a : Pf Γ .bot d) (s : depth A ≤ 430) : Pf Γ A (d+10) := by
  apply (extra (N A) a).impI.classical.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem some (a : Pf Γ (incident S τ i j) d) : Pf Γ (moved S τ i) (d+12) :=
  Deriv.exI (p:=incident S.succ τ.succ i.succ 0) j a (Order.fits (movSmall S τ i))

theorem reverseIncident (a : Pf Γ (incident S τ i j) 0) :
    Pf Γ (incident S τ j i) 36 := by
  have l : Pf (tripleF S τ i j :: Γ) (incident S τ j i) 16 :=
    right (A:=tripleF S τ j i) (B:=tripleF S τ i j) (get (d:=14) List.mem_cons_self)
      (incSmall S τ j i)
  have r : Pf (tripleF S τ j i :: Γ) (incident S τ j i) 16 :=
    left (A:=tripleF S τ j i) (B:=tripleF S τ i j) (get (d:=0) List.mem_cons_self)
      (incSmall S τ j i)
  exact casesOr (A:=tripleF S τ i j) (B:=tripleF S τ j i) (R:=incident S τ j i)
    (Hit.mk a (incSmall S τ i j)) (incSmall S τ j i) l r

end Switch

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
