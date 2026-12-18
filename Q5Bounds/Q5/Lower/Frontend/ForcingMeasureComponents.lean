import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryMap

/-! # Images of the three forcing site components

The setup context already contains Extensionality and the four equality
laws. The common graph links the two final heights, and the two actual
carriers are given in the retained projection. Only the descriptions of
the early order and name domain need to be supplied for those components.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open Prepared (shiftSlots)
open Orders (setF carrierF edgeF)
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

theorem carrierDef : Definition carrierF := by
  have s : depth carrierF ≤ 420 := (Orders.dep_relation 1 0 0).trans (by decide)
  exact ⟨List.mem_append_left _ List.mem_cons_self,
    List.mem_append_left _ (.tail _ List.mem_cons_self),
    s.trans (by decide), (Orders.dep_set _ s).trans (by decide)⟩

theorem orderDef : Definition edgeF :=
  ⟨List.mem_append_left _ (.tail _ (.tail _ List.mem_cons_self)),
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    Orders.dep_edge.trans (by decide), (Orders.dep_set _ Orders.dep_edge).trans (by decide)⟩

theorem namesDef : Definition NameTests.eligible :=
  ⟨List.mem_append_right _ List.mem_cons_self,
    List.mem_append_right _ (.tail _ List.mem_cons_self),
    NameTests.eligible_depth.trans (by decide), NameTests.names_depth.trans (by decide)⟩

private theorem extraClosed {w : HF.Formula 0} (t : closedAtInput w ∈ Ω) :
    Order.closed 19 w ∈ HeadSite.expanded Ω := by
  have a : rename (shiftSlots 1 5) (closedAtInput w) ∈ Prepared.localAt Ω HeadSite.R :=
    .tail _ (.tail _ (List.mem_map_of_mem (.tail _ t)))
  have b := HeadSite.localExtension Ω _ a
  rw [closedAtInput,Line.rename_comp,Line.rename_comp,
    show (shift ∘ shiftSlots 1 5) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at b
  exact b

theorem equalityAt (Ω : List (HF.Formula 1)) :
    Equality (HeadSite.expanded (setupTheory Ω)) := by
  have a := (orderInputs Ω).equality
  have ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ setupTheory Ω :=
    inductionKept (.tail _ (numbersKept (.tail _ List.mem_cons_self)))
  exact ⟨⟨extraClosed a.refl,extraClosed a.symm,extraClosed a.trans,extraClosed a.mem⟩,
    extraClosed ext⟩

abbrev projected := T+48

theorem finalComponents (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (binary (setF carrierF) 14 11) projected ∧
    Pf (HeadSite.expanded Ω) (binary (setF edgeF) 15 11) projected ∧
    Pf (HeadSite.expanded Ω) (binary NameTests.nameSet 16 11) projected := by
  have a := Order.Given.mk (HeadSite.facts Ω).finalOrder
    ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  have b := Order.Given.split a
  have c := Order.Given.split (Order.Given.right b)
  have x := Order.Given.pf (Order.Given.left b)
  have y := Order.Given.pf (Order.Given.left c)
  have z := Order.Given.pf (Order.Given.right c)
  rw [Line.rename_comp,SetArithmetic.two_map] at x y z
  exact ⟨Force.pad x (by decide),y,z⟩

theorem carrierAt (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded (setupTheory Ω)) (entry 5 3 14) (T+635) :=
  (registryAt _).maps (u:=9) (v:=11) (equalityAt Ω) carrierDef (by decide)
    (Force.pad (lastArrow _) (by decide))
    (Force.pad (HeadSite.facts _).sourceE (by decide)) (finalComponents _).1

theorem carrierImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ) :
    Pf Γ (entry (α 5) (α 3) (α 14)) (T+635) := carry i (carrierAt Ω)

theorem orderImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (r : Pf Γ (binary (setF edgeF) x (α 9)) projected) :
    Pf Γ (entry (α 5) x (α 15)) (T+635) := by
  have t := carry i (finalComponents (setupTheory Ω)).2.1
  rw [renBinary] at t
  have uv : Pf Γ (entry (α 5) (α 9) (α 11)) 144 := carry i (lastArrow _)
  exact ((registryAt _).map i).maps ((equalityAt Ω).map i) orderDef (by decide)
    (Force.pad uv (by decide)) r t

theorem namesImage (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (r : Pf Γ (binary NameTests.nameSet x (α 9)) projected) :
    Pf Γ (entry (α 5) x (α 16)) (T+635) := by
  have t := carry i (finalComponents (setupTheory Ω)).2.2
  rw [renBinary] at t
  have uv : Pf Γ (entry (α 5) (α 9) (α 11)) 144 := carry i (lastArrow _)
  exact ((registryAt _).map i).maps ((equalityAt Ω).map i) namesDef (by decide)
    (Force.pad uv (by decide)) r t

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
