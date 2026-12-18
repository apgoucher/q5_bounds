import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents

/-! # Four registered tests for the two order tables

Each table is described by an extensional set equation at a single
parameter. We use the original order registrations, including the
forward moves which identify the descriptions at the second height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open GraphKit
open GraphKit.Orders (carrierF edgeF setF)
open Measure.Pinned (Definition registered carrierDef orderDef)
open SetArithmetic (rename)
open Force (K)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
variable {n m : Nat} {P : HF.Formula 2}

def scopeTests (E : Fin n) : List (HF.Formula n) :=
  [Order.closed n (PureZFCore.sentence .extensionality),
    registered E (.reflect (setF carrierF)),registered E (.move (setF carrierF)),
    registered E (.reflect (setF edgeF)),registered E (.move (setF edgeF))]

theorem scopeLength (E : Fin n) : (scopeTests E).length = 5 := rfl

theorem scopeMap (f : Fin n → Fin m) (E : Fin n) :
    (scopeTests E).map (rename f) = scopeTests (f E) := by
  have h : f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun i => i.elim0
  simp only [scopeTests,List.map_cons,List.map_nil,Order.closed,registered,Line.rename_comp,h]
  rfl

private theorem prices (E : Fin n) (a : Definition P) :
    price (registered E (.reflect (setF P))) ≤ K ∧
    price (registered E (.move (setF P))) ≤ K := by
  have s := a.size
  constructor
  all_goals
    apply capGap
    rw [registered,depth_rename]
    apply (Clause.depth_law _).trans
    simp only [Clause.complexity,Clause.arity]
    omega

theorem scopePrice (E : Fin n) (p : HF.Formula n) (hp : p ∈ scopeTests E) :
    price p ≤ K := by
  simp only [scopeTests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact of_decide_eq_true rfl
  · exact (prices E carrierDef).1
  · exact (prices E carrierDef).2
  · exact (prices E orderDef).1
  exact (prices E orderDef).2

private theorem registeredTable (a : Definition P) : AvailableFunction (setF P) :=
  ⟨moveAt (setF P) (by decide) (a.size.trans (by decide)) (inNames a.send),
    reflectVia (a.size.trans (by decide)) (inNames a.reflect)⟩

theorem scopePaid : Shared (scopeTests 0) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [scopeTests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · rw [Order.closed,Local.ambientRename,
      show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (registeredTable carrierDef).pull))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (registeredTable carrierDef).move)
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (registeredTable orderDef).pull))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (registeredTable orderDef).move)

/-- Every extension of the five hypotheses reads them at the new graph slot. -/
theorem scopeAt {E : Fin n} {f : Fin n → Fin m} {Γ : List (HF.Formula m)}
    (i : Force.extend f (scopeTests E) Γ) : ∀ p ∈ scopeTests (f E), p ∈ Γ := by
  rw [← scopeMap]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact i q hq

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
