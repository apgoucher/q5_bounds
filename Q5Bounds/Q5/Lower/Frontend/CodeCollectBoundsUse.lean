import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsRead
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUnique
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsLeast
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsPair

/-! # Apply the graph bound to a witness supplied later -/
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

/-- Exactly two instance registrations, for Separation and membership induction. -/
def rules (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) :=
  graphRule R count size :: minRules R count size

/-- A common bound may be used after extending the context. The input need
only have some solution in θ, possibly distinct from the least solution. -/
def Collected (Γ : List (HF.Formula n)) (R : HF.Formula (k+2)) (σ : Fin k → Fin n)
    (s θ β : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x i, Pf Δ (inLevelF x (f s)) (2^200) → Pf Δ (.mem i (f θ)) 24 →
      Pf Δ (atPair R (f ∘ σ) x i) 24 → Pf Δ (below R (f ∘ σ) (f β) x) (2^230)

theorem Collected.map (a : Collected Γ R σ s θ β) (u : Force.extend f Γ Δ) :
    Collected Δ R (f ∘ σ) (f s) (f θ) (f β) := by
  intro v Ξ j ext y h l r p
  exact a (f:=j ∘ f) (Force.comp u ext) y h l r p

theorem graphFunctional (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (size : depth R ≤ 300)
    (reg : Pf Γ (regularF θ) 24) (h : Pf Γ (spec R σ θ g V) 0) :
    Pf Γ (VonNeumannArithmetic.functional g) (2^211) := by
  refine functionalOf (σ:=σ) laws reg size ?_
  intro m Δ f u x i e
  have r := carry u h
  rw [renSpec] at r
  exact read (E.map u) size r e

theorem putLeast (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (size : depth R ≤ 300) (tab : Pf Γ (spec R σ θ g V) 0)
    (l : Pf Γ (inLevelF x s) (2^200)) (z : Pf Γ (least R σ θ x i) 0) :
    Pf Γ (entry g x i) (2^222) := by
  let T := ordered x.succ i.succ 0
  let f := added T Γ
  have a : Hit Γ (ex T) 228 := ⟨makePairs pair x i,of_decide_eq_true rfl⟩
  have v := carry f z
  have h := carry f tab
  rw [renSpec] at h
  rw [renLeast] at v
  have r := (Hit.mk v (Order.Compose.small (leastSize size ..))).left
  have m := pairRoom (laws.map f) (top.map f) (carry f lt) (Rank.carryIn f l)
    r.pf (w:=0) a.opened.pf
  refine pad (a.elim (p:=entry g x i) (e:=2^221) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [renameEntry]
  exact done (write size h m a.opened.pf v)

theorem renClause (f : Fin n → Fin m) :
    rename f (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ β) = Search.Reflection.Operation.Forward.Joint.Live.clause (f g) (f u) (f θ) (f β) := by
  simp only [Search.Reflection.Operation.Forward.Joint.Live.clause,rename,renameEntry]
  rfl

theorem useLeast (size : depth R ≤ 300)
    (lt : Pf Γ (.mem s θ) 24) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) (top : CheckRank.Frame Γ θ V)
    (l : Pf Γ (inLevelF x s) (2^200)) (z : Pf Γ (least R σ θ x i) 0)
    (e : Pf Γ (entry g x i) (2^222)) : Pf Γ (below R σ β x) (2^224) := by
  have row := Hit.mk z (Order.Compose.small (leastSize size ..))
  have eq := memOfIn (top.below lt).unif lev l
  have p := (((Hit.mk a (of_decide_eq_true rfl)).atSlot x).atSlot i).ap eq
  have v := ((p.ap row.left.pf).ap e).pf
  have r := trans (ordinalDown (ordOfReg top.reg) t) b v
  refine Goal.raise (d:=2^223+12) ?_ (by decide) (Order.Compose.small (belowSize size ..))
  refine Goal.witness i ?_
  rw [Line.rename_and,rename,renPair]
  exact ((done r).leftRight (done row.right.left.pf)).raise (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
