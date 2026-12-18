import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLive
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
import Q5Bounds.Q5.Lower.Frontend.CodePermutationParts

/-! # A name for each forced pair

Use the same empty condition on both rows. Form an ordered pair of the two
tags in the lower level. Its doubleton component belongs to that same
level by transitivity, and is precisely the required name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Atoms.Equation (openOne)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Symmetry.Image.pairIn from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
local notation "op" => VonNeumannArithmetic.ordered
namespace PairRows

private theorem inLevel (F : CheckRank.Frame Γ κ L) (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem x L) (57+2^120)) (i : Pf Γ (op x c a) 0) : Pf Γ (.mem a L) (2^221) := by
  have k := CheckRank.tagIn (d:=57+2^120) F.ground (pad F.reg (by decide))
    (pad F.lev (by decide)) l (pad (Graph.tagIntro e i) (by decide))
  exact pad k (by decide)

private theorem below (F : CheckRank.Frame Γ κ L) (k : Family.Laws Γ)
    (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem x L) (57+2^120)) (r : Pf Γ (.mem y L) (57+2^120))
    (i : Pf Γ (op x c a) 0) (j : Pf Γ (op y c b) 0)
    (o : Pf Γ (op a b t) 0) (p : Order.Parts Γ a b t s z) :
    Pf Γ (.mem z L) (2^224) := by
  have h := Symmetry.Image.pairIn F k.pair e (inLevel F e l i) (inLevel F e r j)
    (pad o (by decide))
  have m := F.ground.equality.rightMem p.outer
  exact pad (Greatest.Permutation.Diagonal.down F h m) (by decide)

private theorem withTags (k : Family.Laws Γ) (x y : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c a b t, Pf Δ (empty c) 0 → Pf Δ (op (f x) c a) 0 → Pf Δ (op (f y) c b) 0 →
      Pf Δ (op a b t) 0 → Pf Δ .bot d) : Pf Γ .bot (d+1050) := by
  refine pad (openOne (q:=.bot) (e:=d+900) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i h
  refine pad (openOne (q:=.bot) (e:=d+600)
    (Order.makePairs (k.map i).pair x.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j l
  refine pad (openOne (q:=.bot) (e:=d+300)
    (Order.makePairs (k.map (comp i j)).pair y.succ.succ 1)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ v r
  refine pad (openOne (q:=.bot) (e:=d)
    (Order.makePairs (k.map (comp i (comp j v))).pair 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ t o
  exact body (comp i (comp j (comp v t))) 3 2 1 0
    (carry (comp j (comp v t)) h) (carry (comp v t) l) (carry t r) o

end PairRows

theorem withPair (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (r : Inside Γ (targetSite α) (α 12) y (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+1200) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (PairRows.withTags (d:=d+96) k x y ?_) (by omega)
  intro m Δ f i c u v t h g j o
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) o (of_decide_eq_true rfl) ?_
  intro s Θ w r₀ b z p
  have e₀ := comp i r₀
  have L := l.map e₀
  have R := r.map e₀
  have F := (a.map e₀).data
  have P : PairRows Θ (w (f x)) (w (f y)) z :=
    ⟨w c,w u,w v,carry r₀ h,carry r₀ g,carry r₀ j,p.both⟩
  have bound := PairRows.below (c:=w c) F.low (k.map e₀) (carry r₀ h)
    L.low R.low (carry r₀ g) (carry r₀ j) (carry r₀ o) p
  exact body e₀ z P (P.eligible (k.map e₀) F L.live R.live bound)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
