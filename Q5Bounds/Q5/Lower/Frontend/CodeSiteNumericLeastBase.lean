import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive

/-! # Intersection of the live sets closed under the emission rules

The numerical domain N and the larger universe U are different
quantifier bounds. The operator has slots i, Y, U, a, b. Its
intersection filter instead takes i, N, U, a, b.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

def closedAt (O : HF.Formula 5) (N U a b Y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 N.succ)
    (.imp (Strong.test O (four Y.succ U.succ a.succ b.succ) 0) (.mem 0 Y.succ)))

def belongs (O : HF.Formula 5) (N U a b i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.imp (closedAt O N.succ U.succ a.succ b.succ 0) (.mem i.succ 0)))

def family (O : HF.Formula 5) : HF.Formula 5 := belongs O 1 2 3 4 0

theorem closedMap (f : Fin n → Fin m) (O : HF.Formula 5) (N U a b Y : Fin n) :
    rename f (closedAt O N U a b Y) = closedAt O (f N) (f U) (f a) (f b) (f Y) := by
  simp only [closedAt,rename,Strong.renameTest,four_map]
  rfl

theorem belongsMap (f : Fin n → Fin m) (O : HF.Formula 5) (N U a b i : Fin n) :
    rename f (belongs O N U a b i) = belongs O (f N) (f U) (f a) (f b) (f i) := by
  simp only [belongs,rename,closedMap]
  rfl

theorem familyAt (O : HF.Formula 5) (N U a b i : Fin n) :
    Strong.test (family O) (four N U a b) i = belongs O N U a b i := by
  rw [Strong.test,family,belongsMap]
  rfl

theorem closedDepth (O : HF.Formula 5) (N U a b Y : Fin n) :
    depth (closedAt O N U a b Y) = depth O + 3 := by
  simp only [closedAt,depth,Strong.test,depth_rename]
  omega

theorem belongsDepth (O : HF.Formula 5) (N U a b i : Fin n) :
    depth (belongs O N U a b i) = depth O + 6 := by
  simp only [belongs,depth,closedDepth]
  omega

theorem familyDepth (O : HF.Formula 5) : depth (family O) = depth O + 6 :=
  belongsDepth ..

def Monotone (Γ : List (HF.Formula n)) (O : HF.Formula 5) (U a b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X Y i, Pf Δ (subset X Y) 0 → Pf Δ (Strong.test O (four X (f U) (f a) (f b)) i) 0 →
      Pf Δ (Strong.test O (four Y (f U) (f a) (f b)) i) (2^235)

theorem Monotone.map (mono : Monotone Γ O U a b) (k : Force.extend f Γ Δ) :
    Monotone Δ O (f U) (f a) (f b) := fun g => mono (Force.comp k g)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
