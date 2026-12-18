import Q5Bounds.Q5.Lower.Frontend.CodeJointDecoderRows
import Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoin

/-! # Adjunction for the free assignment graph

The same site which constructs the comparison relations also forces
adjunction. Retain it as a closed law so the decoded line can build
a graph of arbitrarily many free-variable values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

open Force DecoderArithmetic
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

theorem adjoinAtRow (Ω : List (HF.Formula 1)) :
    Pf (Row.Input.contextAt Ω) (tr progressSite 0 Fin.elim0 adjoinF) (2^253) := by
  let Δ := Prepare.site :: Row.Input.contextAt Ω
  have i : Force.extend id (site Ω) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory Ω)
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have z : Pf Δ (tr progressSite 0 Fin.elim0 adjoinF) (24*T) := adjoinAt Ω i v'
  exact pad (z.inlineProof a) (by decide)

theorem assembleWithAdjunction (s : ∀ p ∈ ps, depth p ≤ 210)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω))
    (r : Row.Input.Remaining (Order.closed 5 adjoinF :: Mono.Extra.row ps)) :
    SetupProofs (withCollection (base (full (Joint.augment Ω))))
      (Order.closed 5 adjoinF :: Mono.Extra.row ps) := by
  have ready : Filter.Ready (above (Joint.augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := ready.fixed
  have diff := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have comm := Orders.extra o Commutative.small List.mem_cons_self
  have old : ∀ p ∈ Commutative.rowTheory 5, p ∈ Order.closed 5 adjoinF :: Mono.Extra.row ps :=
    fun _ j => .tail _ (List.mem_append_right _ j)
  refine ⟨i,Commutative.fromRow old r,?_,?_,equationsAt k⟩
  · intro a j
    rcases List.mem_cons.mp j with rfl|j
    · exact of_decide_eq_true rfl
    exact Mono.Extra.rowDepth s a j
  intro a j
  rcases List.mem_cons.mp j with rfl|j
  · rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact adjoinAtRow _
  rcases List.mem_append.mp j with j | j
  · obtain ⟨p,u,rfl⟩ := List.mem_map.mp j
    rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact Orders.extra o (s p u) (.tail _ (.tail _ (h p u)))
  exact Commutative.forcedRow k ready.separated diff comm a j

theorem withAdjunction (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (adjoinF :: rows (DecoderLookup.tests ++ ps))) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω))))))
      (Order.closed 5 adjoinF :: Mono.Extra.row ((DecoderLookup.tests ++ ps) ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  change Row.Input.Remaining (Order.closed 5 adjoinF :: Row.Rejection.rowOf (rows (DecoderLookup.tests ++ ps))) at t
  rw [openedRows] at t
  refine assembleWithAdjunction ?_ (retainDecoderTests ps Ω) (p.complete o) o t
  rw [List.append_assoc]
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact (DecoderLookup.small j).trans (by decide)
  rcases List.mem_append.mp j with k | k
  · exact s _ k
  obtain rfl := List.mem_singleton.mp k
  exact DecoderArithmetic.Monotone.small

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
