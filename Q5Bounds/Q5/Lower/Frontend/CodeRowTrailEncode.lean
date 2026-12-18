import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailChild
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead
/-! # The comparisons needed for a marked nonterminal row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

open MP.Witness.Reach (Base marked pointMap)
open private changeAt from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow
open Loaded (after pairRule)

variable {w y : Fin n}

/-- Move the *same* path certificate to the child field selected
by the decoded rule. The flag proof then has no equality to resolve. -/
theorem retarget (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) 0)
    (h : Pf Γ (DecoderArithmetic.Path.point y l M w) 0) :
    Pf Γ (DecoderArithmetic.Path.point x l M w) (2^55) := by
  let u := DecoderArithmetic.Path.point (0 : Fin 4) 1 2 3
  let f := three l M w
  have a : Pf Γ (rename (Fin.cases y f) u) 0 := by
    unfold u
    rw [pointMap]
    exact h
  have s : depth u ≤ 2^50 := (MP.Witness.Reach.sizes ..).1.trans (by decide)
  have b := changeAt E s eq a
  unfold u at b
  rw [pointMap] at b
  exact b

structure TreeRead (Γ : List (HF.Formula n)) (L Z X l D M i h k v : Fin n) : Prop where
  head : Small Γ L h (2^235)
  label : Small Γ L k (2^235)
  value : Small Γ L v (2^230)
  pair : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^235)

theorem TreeRead.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (t : TreeRead Γ L Z X l D M i h k v) (j : Force.extend g Γ Δ) :
    TreeRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) (g i) (g h) (g k) (g v) := by
  have p := Strong.carry j t.pair
  rw [Probe.badMap] at p
  exact ⟨t.head.map j,t.label.map j,t.value.map j,p⟩

theorem TreeRead.enter (t : TreeRead Γ L Z X l D M i h k v) (a : Local p)
    (hit : Pf Γ (Probe.bad child L Z X l D M i h k v) d) (hd : d ≤ 2^235) :
    Pf Γ (turn p L Z X l D M i) (2^235+206) :=
  descend p t.head t.label ⟨pad t.value.num (by decide),pad t.value.lt (by decide)⟩ t.pair (pad hit hd) ((turnDepth a ..).trans (by decide))

structure ForkRead (Γ : List (HF.Formula n)) (L Z X l D M i h k v x y : Fin n) : Prop where
  left : Small Γ L x (2^234)
  right : Small Γ L y (2^234)
  pair : Pf Γ (after pairRule L Z X l D M i h k v x y) (2^234)

/-- Arithmetical inputs for the two forms of child. They concern only
positive comparisons and flags at the selected operand. -/
structure Encoding (Γ : List (HF.Formula n)) (L Z X l D M w : Fin n) : Prop where
  tree {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v, Small Δ (g L) i 0 → Pf Δ (number h) 0 →
      Pf Δ (number k) 0 → Pf Δ (number v) 0 → Pf Δ (Recognize.shape i h k v) 0 →
      TreeRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) i h k v
  fork {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Small Δ (g L) v (2^230) →
      Pf Δ (number x) 0 → Pf Δ (number y) 0 → Pf Δ (Native.pair v x y) 0 →
      ForkRead Δ (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y
  direct {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v, Pf Δ (number v) 0 →
      Pf Δ (DecoderArithmetic.Path.point v (g l) (g M) (g w)) (2^55) →
      Pf Δ (Probe.bad (flag 8) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v) (2^234)
  left {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Pf Δ (number x) 0 →
      Pf Δ (DecoderArithmetic.Path.point x (g l) (g M) (g w)) (2^55) →
      Pf Δ (after (flag 9) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234)
  right {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} :
    Force.extend g Γ Δ → ∀ i h k v x y, Pf Δ (number y) 0 →
      Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) (2^55) →
      Pf Δ (after (flag 10) (g L) (g Z) (g X) (g l) (g D) (g M) i h k v x y) (2^234)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
