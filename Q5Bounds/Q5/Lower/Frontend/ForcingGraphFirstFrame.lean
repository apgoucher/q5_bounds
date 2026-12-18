import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexChecks
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGround
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCLocate

/-! # Read the actual forcing tables in the first DC calculation

The carrier and relation are the two objects just chosen. The uniform
check law, Pairing and the closed laws paid at the original scope survive
all nine choices. The failure calculation can now use ordinary set slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient)
open GraphKit.Orders (carrierF edgeF)
open Force (K Pf get)
open Stored (D H)
open Hierarchy.FirstHead (carrier relation locate failureF withCheck locateOfFailure)
open Hierarchy.FirstHead.CheckLow.Build (allChecks)
open SetArithmetic (rename)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private DC.carryClosed DC.recordFacts
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
variable {Ω : List (HF.Formula 0)}

def failureFrame (Ω : List (HF.Formula 0)) : List (HF.Formula 3) :=
  carrier :: relation :: allAt 2 :: Order.closed 3 allChecks ::
    Order.pairLaw 3 :: Order.closed 3 (PureZFCore.sentence .extensionality) ::
    (Ω.map (Order.closed 3) ++ Stored.theory 3)

abbrev FundedOrder := D scope (atGraph kappa GraphKit.Orders.both) (ceiling-2^248)

theorem FundedOrder.small (o : FundedOrder) : SmallOrder := Stored.grow o

def Grounded (Ω : List (HF.Formula 0)) : Prop :=
  ∀ p ∈ Ω, D context (ambient p Fin.elim0) (ceiling-2^248)

theorem failureEq : Order.EqEnv (failureFrame Ω) :=
  (Stored.env 3).weaken (fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (List.mem_append_right _ i)))))))

private theorem closedAtTables {p : HF.Formula 0}
    (a : D context (ambient p Fin.elim0) (ceiling-2^248)) :
    D tables (Line.read (Order.closed 3 p) positioned) (ceiling-2^247) := by
  rw [Order.closed,Line.read_rename,Line.read_ambient,
      show positioned ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (DC.carryClosed (DC.carryClosed (atRanks a)))

theorem failureSupply (o : FundedOrder) (paid : Grounded Ω) :
    Supply tables positioned (failureFrame Ω) K (ceiling-2^247) := by
  have c := DC.recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have r := DC.recordFacts (Γ:=scope) (x:=kappa) smallR
  have h : ∀ i, D tables (RawAccessibleNames.guard (positioned i)) (ceiling-2^247) :=
    fun i => Stored.grow (liveAtTables i)
  refine ⟨h,?_⟩
  intro p hp
  simp only [failureFrame,List.mem_cons,List.mem_append] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|i|i
  · rw [Line.read_ambient,carrier,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow c.2
  · have v := (r.2.lift .raw).weaken (recordAt carrierF (up kappa))
    rw [Compose.weaken,binaryMap] at v
    rw [Line.read_ambient,relation,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow v
  · rw [Line.read_ambient,allAt,Local.ambientRename]
    exact Stored.grow ((liftAtGraph ((liftAtGraph o).weaken (recordAt edgeF kappa))).weaken
      (recordAt carrierF (up kappa)))
  · exact closedAtTables (Stored.grow Hierarchy.FirstHead.CheckLow.Build.atSetup)
  · exact closedAtTables (p:=PureZFCore.sentence .pairing)
      (Pairing.ground.enlarge (by decide) (by decide))
  · exact closedAtTables (Hierarchy.extensionality.enlarge (by decide) (by decide))
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    exact closedAtTables (paid q j)
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    exact closedAtTables ((RawSeparate.startLaws _ j).enlarge (by decide) (by decide))

/-- The failed check places all names in a single container via the actual
pair axiom. The open proof has room for arbitrary additional closed laws
derived in the initial context. -/
theorem locateAt (o : FundedOrder) (paid : Grounded Ω)
    (h : Pf (withCheck (failureFrame Ω)) failureF (2^246)) :
    D tables (ambient locate positioned) ceiling := by
  have b := locateOfFailure failureEq
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (get (.head _)) (get (.tail _ (.head _))) h
  have r := b.transport le_rfl (failureSupply o paid)
  rw [Line.read_ambient] at r
  exact Stored.grow r

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
