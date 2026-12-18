import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular
import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank

/-! # Least witnesses below a regular ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

/-- The two distinguished slots are the index and its proposed bound.
The remaining parameters travel together through every extension. -/
def atPair (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (x i : Fin n) :=
  rename (Fin.cases x (Fin.cases i σ)) R

def least (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  andF (.mem i θ) (andF (atPair R σ x i) (.all (.imp (.mem 0 i.succ)
    (.imp (atPair R (Fin.succ ∘ σ) x.succ 0) .bot))))

def below (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (β x : Fin n) :=
  ex (andF (.mem 0 β.succ) (atPair R (Fin.succ ∘ σ) x.succ 0))

theorem renPair (f : Fin n → Fin m) :
    rename f (atPair R σ x i) = atPair R (f ∘ σ) (f x) (f i) := by
  rw [atPair,Line.rename_comp,atPair]
  congr 1
  exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem renLeast (f : Fin n → Fin m) :
    rename f (least R σ θ x i) = least R (f ∘ σ) (f θ) (f x) (f i) := by
  simp only [least,Line.rename_and,rename,renPair]
  rfl

theorem renBelow (f : Fin n → Fin m) :
    rename f (below R σ β x) = below R (f ∘ σ) (f β) (f x) := by
  simp only [below,Line.rename_ex,Line.rename_and,rename,renPair]
  rfl

theorem leastSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (θ x i : Fin n) :
    depth (least R σ θ x i) ≤ 325 := by
  simp only [least,atPair,depth_and,depth,depth_rename]
  omega

theorem belowSize (size : depth R ≤ 300) (σ : Fin k → Fin n) (β x : Fin n) :
    depth (below R σ β x) ≤ 315 := by
  simp only [below,atPair,depth_and,depth_ex,depth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.CollectBounds
end
