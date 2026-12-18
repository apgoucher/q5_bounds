import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowRankPair

/-! # Local obligations for the two totality inductions -/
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
open Order.Compose (Goal done Hit renIn)
open Decide
variable {ν α β : Fin n}

def value (G α x : Fin n) := ex (andF (inLevelF 0 α.succ) (entry G.succ x.succ 0))

def image (t : Target) (G T ν v : Fin n) :=
  ex (andF (inLevelF 0 ν.succ) (member t G.succ T.succ v.succ 0))

/-- The induction hypothesis restricted to levels strictly below ν. -/
def Below (Γ : List (HF.Formula n)) (G ν : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ β x, Pf Δ (.mem β (f ν)) (2^140) → Pf Δ (inLevelF x β) (2^140) →
      Pf Δ (value (f G) β x) (2^190)

theorem Below.map (s : Below Γ G ν) (i : Force.extend f Γ Δ) :
    Below Δ (f G) (f ν) := fun j => s (comp i j)

theorem valueSize (G α x : Fin n) : depth (value G α x) ≤ 70 := by
  have := dep_in (0 : Fin (n+1)) α.succ
  simp only [value,depth_ex,depth_and,entryDepth]; omega

theorem imageSize (t : Target) (G T ν v : Fin n) : depth (image t G T ν v) ≤ 230 := by
  have := dep_in (0 : Fin (n+1)) ν.succ
  have := depMember t G.succ T.succ v.succ 0
  simp only [image,depth_ex,depth_and]; omega

theorem renValue (f : Fin n → Fin m) :
    rename f (value G α x) = value (f G) (f α) (f x) := by
  unfold value
  rw [Line.rename_ex,Line.rename_and,renIn,Graph.entryEq]
  rfl

theorem renImage (f : Fin n → Fin m) :
    rename f (image t G T ν v) = image t (f G) (f T) (f ν) (f v) := by
  unfold image
  rw [Line.rename_ex,Line.rename_and,renIn,renMember]
  rfl

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
