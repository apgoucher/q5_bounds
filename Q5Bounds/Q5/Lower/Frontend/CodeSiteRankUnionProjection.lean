import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank

/-! # Projecting two consecutive active entries for Union

A projected condition s must retain both the entry v of x and the
entry z of v. Bound v first and reuse a single comparison against
all low labels. The output puts both z and s in the chosen stage,
which are the two bounds needed by Filter.rowAtLevel.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf valid edge get pad carry comp)
open Decide
open Measure.Pinned (targetSite)
open Atoms.EqLogic (active carryActive)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α : Fin 19 → Fin n} {θ J x v z t M : Fin n}
attribute [local irreducible] Atoms.EqLogic.active

theorem project (a : Stage Γ α x θ J) (hi : CheckRank.Frame Γ (α 11) M)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (first : Pf Γ (Atoms.EqLogic.active (targetSite α) t v x) 512)
    (second : Pf Γ (Atoms.EqLogic.active (targetSite α) t z v) 512)
    {q : HF.Formula n} (sq : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s, Pf Δ (.mem (f z) (f J)) 0 →
        Pf Δ (.mem s (f J)) 0 → Pf Δ (Force.valid (targetSite (f ∘ α)) s) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) (f t) s) 0 →
        Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) s (f v) (f x)) 0 →
        Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) s (f z) (f v)) 0 →
        Pf Δ (rename f q) d) :
    Pf Γ q (d+2^242) := by
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=2^241+d)
    a.low hi a.below a.order a.pair a.law vt sq ?_) (by omega)
  intro m Δ f i s cut low vs ts
  have b := a.map i
  have compare : Activity.Compare Δ (targetSite (f ∘ α)) (f J) (f t) s :=
    cut.compare (w:=targetSite (f ∘ α)) (hi.map i) b.below b.order b.pair
  have upper := Activity.project b.low compare vs b.inside (carryActive i first)
  have mid := Activity.child b.low b.inside (carryActive i first)
  let P := HF.Formula.mem (f v) (f J)
  have j := Force.addContext Δ P
  have small : Pf (P :: Δ) P 512 := get List.mem_cons_self
  have step := Order.extra P (carryActive i second)
  have child := (Activity.child (b.low.map j) small step).inlineProof mid
  have lower := (Activity.project (b.low.map j) (compare.map j)
    (Order.extra P vs) small step).inlineProof mid
  let w := targetSite (f ∘ α)
  let Ξ := [HF.Formula.mem (f z) (f J), .mem s (f J), edge w (f t) s,
    Atoms.EqLogic.active w s (f v) (f x), Atoms.EqLogic.active w s (f z) (f v)] ++ Δ
  have k : Force.extend f Γ Ξ := fun _ h => List.mem_append_right _ (i _ h)
  have out := go k s (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (vs.weaken (fun _ h => List.mem_append_right _ h))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  apply out.supplyAll le_rfl
  intro y hy
  simp only [Ξ, List.cons_append, List.nil_append, List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | h
  · exact pad child (by decide)
  · exact pad low (by decide)
  · exact pad ts (by decide)
  · exact pad upper (by decide)
  · exact pad lower (by decide)
  · exact get h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
