import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveCommon

/-! # A common bound at any regular height

The regularity clause can bound two indices simultaneously once
there are two distinct keys in a single earlier level. Given an empty
set x, take x and {x}. Starting at α, enlarge twice within c. The
first enlargement contains x and the second contains both keys. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
open Atoms.Equation (openOne makeSet)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

private theorem distinct (E : Order.EqEnv Γ) (e : Pf Γ (empty x) 0)
    (o : Pf Γ (doubleton x x y) 0) :
    Pf Γ (Force.N (.eq x y)) 512 := by
  let D := HF.Formula.eq x y
  have k := E.push D
  have h : Pf (D :: Γ) D 0 := get List.mem_cons_self
  have p := k.back h (Order.extra D (E.leftMem (pad o (by decide))))
  have n : Pf Γ (Force.N (.mem x x)) 2 :=
    (e.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact (ap (Order.extra D n) p).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem commonAt (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (i : Pf Γ (.mem α c) 24) (j : Pf Γ (.mem β c) 24)
    (u₀ : Pf Γ (.mem α u) 24) (v₀ : Pf Γ (.mem u v) 24)
    (u₁ : Pf Γ (.mem u c) 24) (v₁ : Pf Γ (.mem v c) 24) :
    Pf Γ (Live.common α β c) (2^123+351) := by
  have low := a.below u₁
  have high := a.below v₁
  have l := fromLower low.ground low.ordinal low.existsLevel
    (lowerOfBound u₀ (CheckRank.emptyBound (pad e (by decide)) α))
  have t := mono high.ground high.ordinal high.existsLevel v₀ l
  refine openOne (q:=Live.common α β c) (e:=2^123+303)
    (makeSet pair x x) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f o
  have m := Rank.carryIn f l
  have d := Rank.doubleRank (low.map f) (high.map f) (carry f v₀)
    (pad o (by decide)) m m
  exact Live.twoKeys (a.map f) (carry f v₁) (Graph.carryPair f pair)
    (distinct (x:=x.succ) (y:=0) (a.map f).ground.equality (carry f e) o)
    (pad (Rank.carryIn f t) (by decide)) (pad d (by decide)) (carry f i) (carry f j)

theorem commonBelow (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (i : Pf Γ (.mem α c) 24) (j : Pf Γ (.mem β c) 24) :
    Pf Γ (Live.common α β c) (2^123+447) := by
  refine openOne (q:=Live.common α β c) (e:=2^123+399)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f h
  have l := Hit.mk h (of_decide_eq_true rfl)
  refine openOne (q:=Live.common α.succ β.succ c.succ) (e:=2^123+351)
    ((a.map f).limit l.right.pf).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ g k
  have r := Hit.mk k (of_decide_eq_true rfl)
  have z := comp f g
  exact commonAt (x:=x.succ.succ) (u:=1) (v:=0) (a.map z) (Graph.carryPair z pair)
    (carry z e) (carry z i) (carry z j) (carry g l.left.pf) r.left.pf
    (carry g l.right.pf) r.right.pf

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
