import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBounded

/-! # Collect ordinal bounds uniformly without Choice -/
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

open Search.Reflection.Operation.Forward.Joint.Live (requestOf)
local notation "LimitClause" => Search.Reflection.Operation.Forward.Joint.Live.clause
local notation "LimitTest" => Search.Reflection.Operation.Forward.Joint.Live.test

private theorem withGraph
    (paid : GroundRules.Ready Γ (minRules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (tab : Pf Γ (spec R σ θ g V) 0)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^221) := by
  let T := andF (level s.succ 0) (LimitTest 0 θ.succ)
  let P := andF (.mem 0 θ.succ.succ) (LimitClause g.succ.succ 1 θ.succ.succ 0)
  let z := added T Γ
  let v := added P (T :: Γ.map (rename Fin.succ))
  let w := Force.comp z v
  have a : Hit Γ (ex T) 99 := requestOf top lt
  have s₀ := carry z tab
  rw [renSpec] at s₀
  have func := graphFunctional (laws.map z) (E.map z) size (top.map z).reg s₀
  have t := a.opened.right.atSlot g.succ
  rw [rename,Search.Reflection.Operation.Forward.Joint.Live.bound,Line.rename_comp,SetArithmetic.three_map] at t
  have p : Hit (T :: Γ.map (rename Fin.succ)) (ex P) (2^211+1) := t.ap func
  have lev := carry v a.opened.left.pf
  rw [renLevel] at lev
  have r := carry w tab
  rw [renSpec] at r
  refine pad (a.elim (p:=Q) (e:=d+2^219+48) ?_ smallQ) (by omega)
  refine (p.elim (p:=rename Fin.succ Q) (e:=d+2^219) ?_).raise (by omega)
  apply done
  refine afterBound (d:=d) (paid.map w) (laws.map w) (w _ pair) (top.map w)
    (carry w lt) r lev p.opened.right.pf p.opened.left.pf (carry w init)
    (by rw [depth_rename,depth_rename]; exact smallQ) ?_
  intro m Δ f h β t l q
  rw [Line.rename_comp,Line.rename_comp]
  exact body (f:=f ∘ (Fin.succ ∘ Fin.succ)) (Force.comp w h) β t l q

/-- Given a partial relation on V_s × θ, pick a single β with α ∈ β ∈ θ.
For each x in V_s with a witness in θ, the child can recover a witness
in β in any extended context. No choice function is assumed. -/
theorem collect (count : k ≤ 8) (size : depth R ≤ 300)
    (paid : GroundRules.Ready Γ (rules R count size))
    (laws : Joint.Ordinals.Inputs Γ) (E : EqEnv Γ) (pair : pairLaw n ∈ Γ)
    (top : CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (init : Pf Γ (.mem α θ) 24) (smallQ : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β, Pf Δ (.mem β (f θ)) 24 → Pf Δ (.mem (f α) β) 24 →
        Collected Δ R (f ∘ σ) (f s) (f θ) β → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^232) := by
  have a := separate (count:=count) (size:=size) (paid _ List.mem_cons_self) σ θ V
  have r : GroundRules.Ready Γ (minRules R count size) :=
    fun _ h => paid _ (.tail _ h)
  let w := added (spec R (Fin.succ ∘ σ) θ.succ 0 V.succ) Γ
  refine pad (a.elim (p:=Q) (e:=d+2^221) ?_ smallQ) (by omega)
  apply done
  refine withGraph (d:=d) (r.map w) (laws.map w) (E.map w) (w _ pair)
    (top.map w) (carry w lt) a.opened.pf (carry w init)
    (by rw [depth_rename]; exact smallQ) ?_
  intro m Δ f h β t l q
  rw [Line.rename_comp]
  exact body (Force.comp w h) β t l q

end Q5Bounds.Frontend.SetProof.CollectBounds
end
