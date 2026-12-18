import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder

/-! # The order used when opening a bounded failure

The closed inputs of the preorder proof can be read at any site.
Only the two defining equations and the regularity of the height
depend on the witnesses. The same proof thus applies to both orders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open CodeInduction.ForcedFinish
open GraphKit (ambient depth depth_rename)
open GraphKit.Orders (carrierF edgeF setF)
open GraphKit.Premise (atIndex)
open SetArithmetic (rename two)
open Force (Pf K pad carry)
open Order.Compose Order.Compose.Joint.Ordinals
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private DC.First.orderAt from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def orderTheory : List (HF.Formula 7) := DC.First.ordList.map (Order.closed 7)

/-- Use the original order construction with the smaller budget required
before adjoining the rest of the shared graph inputs. -/
private theorem shortOrd (p : HF.Formula 0) (h : p ∈ DC.First.ordList) :
    Stored.D context (ambient p Fin.elim0) (2^253+2^240) := by
  simp only [DC.First.ordList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · exact RawMeet.ground.enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Change.condition (by decide)
      (Order.Change.conditionDepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.Q (by decide)
      (Qdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.C (by decide)
      (Cdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem orderPaid : Shared orderTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (shortOrd q hq))

theorem orderCost (q : HF.Formula 7) (h : q ∈ orderTheory) : price q ≤ K := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply capGap
  rw [Order.closed,depth_rename]
  simp only [DC.First.ordList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem orderLength : orderTheory.length ≤ 100 := by decide

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n} {C D κ : Fin n}

private theorem atSite (i : Force.extend f orderTheory Γ)
    (carrier : Pf Γ (rename (two C κ) (setF carrierF)) 0)
    (order : Pf Γ (rename (two D κ) (setF edgeF)) 0)
    (lim : Pf Γ (atIndex GraphKit.Orders.limitStage κ) 0)
    (N : Fin n) : Force.OrderAt Γ ⟨C,D,N⟩ := by
  have a : Order.Inputs DC.First.ordLaws Γ (f 0) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    have t := i _ (List.mem_map_of_mem (f:=Order.closed 7) hz)
    rw [Order.closed,Line.rename_comp] at t
    rw [closedAtInput,Line.rename_comp]
    rwa [show (fun _ : Fin 1 => f 0) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
      f ∘ (Fin.elim0 : Fin 0 → Fin 7) from funext fun j => j.elim0]
  have sz : depth GraphKit.Orders.limitStage ≤ 1000 := by decide +kernel
  rw [atIndex,GraphKit.Orders.limitStage,Line.rename_and] at lim
  have r := lim.left (capGap (by rw [← Line.rename_and,depth_rename]; exact sz))
  exact DC.First.orderAt (C:=C) (s:=κ) (R:=D) a carrier order (pad r (by decide)) N

theorem preorder (i : Force.extend f orderTheory Γ)
    (carrier : Pf Γ (rename (two C κ) (setF carrierF)) 0)
    (order : Pf Γ (rename (two D κ) (setF edgeF)) 0)
    (lim : Pf Γ (atIndex GraphKit.Orders.limitStage κ) 0)
    (N : Fin n) : Force.Preorder Γ ⟨C,D,N⟩ := by
  refine ⟨atSite i carrier order lim N,?_⟩
  intro m Δ g j
  have c := carry j carrier
  have o := carry j order
  have l := carry j lim
  rw [Line.rename_comp,SetArithmetic.two_map] at c o
  rw [renIndex] at l
  exact atSite (Force.comp i j) c o l (g N)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
