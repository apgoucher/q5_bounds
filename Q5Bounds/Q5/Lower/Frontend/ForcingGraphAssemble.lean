import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

/-! # Two remaining deductions for the collected graph

The height witnesses and all registered clauses refer to the same
graph in the newest slot of GraphCollect.opened. Functionality and
downward closure are supplied directly from its raw description. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open RawAccessibleNames (guard)
open Source (Deduction)
open Proof
open CodeInduction.Quot (nm)
open Stored (D)
open RawUnion (Idx)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat} {E : Idx F}
  {P Q : HF.Formula 1}

def atGraph (E : Idx F) (p : HF.Formula 1) := ambient p (fun _ => nm E)

private theorem collect {cs : List Clause} (h : depth (Clause.laws cs) ≤ 580)
    (live : D Γ (guard (nm E)) d)
    (each : ∀ e ∈ cs, D Γ (atGraph E e.law) d) :
    D Γ (atGraph E (Clause.laws cs)) (d+(2+cs.length*24)) := by
  have s : Supply Γ (fun _ : Fin 1 => nm E) (cs.map Clause.law) K d := by
    refine ⟨fun _ => live,?_⟩
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    rw [Line.read_ambient]
    exact each e he
  have v := (collectLaws (Δ:=cs.map Clause.law)
    (fun e he => List.mem_map_of_mem he) h).transport le_rfl s
  rw [Line.read_ambient] at v
  exact v

private theorem compile (hp : depth P ≤ 580) (hq : depth Q ≤ 580)
    (live : D Γ (guard (nm E)) d) (levels : D Γ (atGraph E (heights P)) d)
    (fn : D Γ (atGraph E (functional 0)) d) (down : D Γ (atGraph E Premise.downward) d)
    (other : D Γ (atGraph E Q) d) :
    D Γ (ambient (Premise.sentence P Q) Fin.elim0) (d+699) := by
  have s : Supply Γ (fun _ : Fin 1 => nm E) (facts P Q) K d := by
    refine ⟨fun _ => live,?_⟩
    intro p r
    rw [Line.read_ambient]
    simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl | rfl | rfl | rfl
    · exact levels
    · exact fn
    · exact down
    · exact other
  have v := (assemble hp hq).transport le_rfl s
  rw [closedAtInput,Line.read_rename,Line.read_ambient,
    show (fun _ : Fin 1 => nm E) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0] at v
  exact v

private theorem registeredDepth : depth (Clause.laws tests.clauses) ≤ 580 := by
  have h := Clause.depth_laws (cs:=tests.clauses) (D:=470) (K:=4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at h
  exact h.trans (by decide)

abbrev allowance := 2^254 - 1200

def Levels : Prop := D opened (atGraph .here (heights dcStage)) allowance

def Registered : Prop :=
  ∀ c ∈ tests.clauses, D opened (atGraph .here c.law) allowance

private theorem live : D opened (guard top) allowance := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

theorem ofInputs (l : Levels) (c : Registered) : remaining := by
  unfold Levels at l
  have v := collect (E:=.here) (cs:=tests.clauses) registeredDepth live c
  rw [tests.count] at v
  have t := compile (P:=dcStage) (Q:=Clause.laws tests.clauses) (d:=allowance+362) (E:=.here) Critical.stageDepth registeredDepth
    (live.enlarge le_rfl (by decide)) (l.enlarge le_rfl (by decide))
    (Stored.quotientFunctional.enlarge le_rfl (by decide))
    (Stored.quotientDownward.enlarge le_rfl (by decide)) v
  exact t.enlarge le_rfl (by decide)

theorem finish (l : Levels) (c : Registered) : Critical.Local.GraphDomain.remaining :=
  withEdges (ofInputs l c)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
