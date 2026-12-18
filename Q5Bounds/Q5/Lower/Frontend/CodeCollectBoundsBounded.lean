import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUse
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBump

/-! # A single bound from the regularity clause -/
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

private theorem recover
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) (l : Pf Γ (inLevelF x s) (2^200))
    (r : Pf Γ (.mem i θ) 24) (p : Pf Γ (atPair R σ x i) 24) :
    Pf Γ (below R σ β x) (2^230) := by
  let T := least R (Fin.succ ∘ σ) θ.succ x.succ 0
  let f := added T Γ
  have e : Hit Γ (ex T) (2^210) := by
    refine ⟨minimum paid top.reg r p,?_⟩
    have z : depth T ≤ 325 := leastSize size ..
    rw [depth_ex]; omega
  have z := carry f tab
  have v := carry f lev
  have c := carry f a
  rw [renSpec] at z
  rw [renLevel] at v
  rw [renClause] at c
  have entry := putLeast (laws.map f) (f _ pair) (top.map f) (carry f lt)
    size z (Rank.carryIn f l) (i:=0) e.opened.pf
  refine pad (e.elim (p:=below R σ β x) (e:=2^224) ?_
    (Order.Compose.small (belowSize size ..))) (by decide)
  rw [renBelow]
  exact done (useLeast size (carry f lt) v c (carry f b)
    (carry f t) (top.map f) (Rank.carryIn f l) e.opened.pf entry)

theorem collectedOf
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j β) 24)
    (t : Pf Γ (.mem β θ) 24) : Collected Γ R σ s θ β := by
  intro m Δ f z x i l r p
  have e := carry z tab
  have v := carry z lev
  have c := carry z a
  rw [renSpec] at e
  rw [renLevel] at v
  rw [renClause] at c
  exact recover (paid.map z) (laws.map z) (z _ pair) (top.map z)
    (carry z lt) e v c (carry z b) (carry z t) l r p

/-- Retain the graph and the two universal clauses of regularity while
introducing the final strict bound above the previous head. -/
theorem afterBound
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0) (lev : Pf Γ (level s u) 24)
    (a : Pf Γ (Search.Reflection.Operation.Forward.Joint.Live.clause g u θ j) 24) (b : Pf Γ (.mem j θ) 24)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^219) := by
  refine bump (d:=d) laws top.reg init b smallQ ?_
  intro m Δ f z β t l r
  have e := carry z tab
  have v := carry z lev
  have c := carry z a
  rw [renSpec] at e
  rw [renLevel] at v
  rw [renClause] at c
  exact body z β t l (collectedOf (paid.map z) (laws.map z) (z _ pair) (top.map z)
    (carry z lt) e v c r t)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
