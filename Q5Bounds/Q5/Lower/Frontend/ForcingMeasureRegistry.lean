import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

/-! # Reading the graph clauses in the actual expanded context

For a component defined by a binary formula P(x,a), reflect its
existence at the early height a. This gives an x with an image y.
Moving P gives P(y,b) at the final height b. Uniqueness by
Extensionality identifies x and y with the sets already in the site.
Membership transfer now gives the carrier law of the forward pin step.
The same argument applies to the order and name set.

This uses actual clauses of Critical.graph. The action on a general
forced negation still requires constructing the corresponding relation
in the reflected enclosure. Membership transfer at the endpoints alone
does not handle the target universal quantifier.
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

open private Prepared.Bearing.matrixDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf Order.Given.size
  Order.Given.left Order.Given.right from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

def registered (e : Fin n) (c : Clause) := rename (fun _ => e) c.law

structure Registry (Γ : List (HF.Formula n)) (e : Fin n) : Prop where
  read (c : Clause) : c ∈ tests.clauses → Pf Γ (registered e c) 552

theorem Registry.map (g : Registry Γ e) (i : Force.extend f Γ Δ) : Registry Δ (f e) := by
  constructor
  intro c hc
  have t := carry i (g.read c hc)
  rw [registered,Line.rename_comp] at t
  exact t

private theorem selectClause {cs : List Clause} {c : Clause} {l : Nat}
    (all : Pf Γ (rename (fun _ => e) (Clause.laws cs)) l)
    (sm : depth (Clause.laws cs) ≤ 710) (i : c ∈ cs) :
    Pf Γ (registered e c) (l+24*cs.length) := by
  induction cs generalizing l with
  | nil => exact False.elim (List.not_mem_nil i)
  | cons d ds ih =>
    have r := Order.Given.split (Order.Given.mk all ((depth_rename ..).le.trans sm))
    rw [Clause.laws,depth_and] at sm
    rcases List.mem_cons.mp i with rfl | h
    · exact Force.pad (Order.Given.pf (Order.Given.left r)) (by rw [List.length_cons]; omega)
    have k := ih (Order.Given.pf (Order.Given.right r)) (by omega) h
    exact Force.pad k (by rw [List.length_cons]; omega)

private theorem allLaws (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (rename (fun _ => 5) (Clause.laws tests.clauses)) 192 ∧
    depth (Clause.laws tests.clauses) ≤ 710 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.right (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  have f := Order.Given.right (Order.Given.split e)
  have g := Order.Given.right (Order.Given.split f)
  have t := Order.Given.right (Order.Given.split g)
  rw [Premise.atIndex,Line.rename_comp,
    show HeadSite.graphSlots ∘ (fun _ : Fin 1 => 0) = (fun _ => 5) from rfl] at t
  exact ⟨Order.Given.pf t,(depth_rename ..).ge.trans (Order.Given.size t)⟩

theorem registryAt (Ω : List (HF.Formula 1)) :
    Registry (HeadSite.expanded Ω) 5 := by
  obtain ⟨u,v⟩ := allLaws Ω
  constructor
  intro c i
  have t := selectClause (e:=5) u v i
  rw [tests.count] at t
  exact t

theorem lastArrow (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (entry 5 9 11) 144 := by
  have a := Order.Given.mk (HeadSite.full Ω)
    ((depth_rename _ matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Order.Given.right (Order.Given.split a)
  have c := Order.Given.right (Order.Given.split b)
  have d := Order.Given.left (Order.Given.split c)
  have e := Order.Given.right (Order.Given.split d)
  exact Order.Given.pf (Order.Given.right (Order.Given.split e))

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
