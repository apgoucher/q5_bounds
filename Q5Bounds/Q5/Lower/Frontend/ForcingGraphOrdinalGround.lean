import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup
import Q5Bounds.Q5.Lower.Frontend.CodeUnion
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists

/-! # Ground instances used to compare omega with the initial rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open SetArithmetic (rename)
open Stored (D H)
open Order.Compose.Joint.Simple (laws inputs)
open Force (Pf get pad)
open Source.Forcing.Realize.Critical
open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)
open Q5Bounds.Theory (transitiveFormula)
open VonNeumannArithmetic (ex number successor)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {n : Nat} {Γ : List (HF.Formula n)}

def extraLaws : List (HF.Formula 0) :=
  [emptySet, PureZFCore.sentence .pairing, PureZFCore.sentence .union,
    NumberSetup.separation, PathSeparate.sepF (number (0 : Fin 1)),
    PathSeparate.sepF (transitiveFormula (0 : Fin 1))]

private theorem prepared {p : HF.Formula 0} (i : p ∈ extraLaws) :
    D context (ambient p Fin.elim0) 30000 := by
  simp only [extraLaws,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact groundEmpty.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.sepGround (P:=NumberSetup.predicate) (by decide)).enlarge
      (by decide) (by decide)
  · exact Hierarchy.numeralFilters.1.enlarge (by decide) (by decide)
  · exact (PathSeparate.sepGround (transitiveFormula (0 : Fin 1)) (by decide)
      (by decide +kernel)).enlarge (by decide) (by decide)

def allAt (x : Fin n) := rename (fun _ => x) GraphKit.Orders.both
def belowAt (x : Fin n) := rename (fun _ => x) GraphKit.Premise.aboveOmega
def groundFrame :=
  allAt (0 : Fin 1) :: (extraLaws.map (Order.closed 1) ++ Stored.theory 1)

theorem groundEq : Order.EqEnv groundFrame :=
  (Stored.env 1).weaken (fun _ i => .tail _ (List.mem_append_right _ i))

/-- Leave exactly the height of the deduction from the order laws to
the assertion that the critical ordinal contains omega. -/
abbrev SmallOrder := D scope (atGraph kappa GraphKit.Orders.both) (ceiling-2^224)

theorem withGround (o : SmallOrder) :
    Stored.S scope (fun _ : Fin 1 => kappa) (laws groundFrame) (ceiling-2^224) := by
  have a : H scope kappa (ceiling-2^224) :=
    Stored.grow ((((readRank (P:=Third.scope) (Graph.up L)).1).lift .raw).weaken
      (ranked (Graph.up Third.Y)))
  have t := Stored.init eqLaws (d:=ceiling-2^224) (by decide) (fun _ : Fin 1 => kappa)
    (fun _ => a)
  refine withOrdinals (by decide) ⟨t.live,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · rw [allAt,Line.read_ambient,Local.ambientRename]
    exact o
  rcases List.mem_append.mp h with v|v
  · obtain ⟨q,i,rfl⟩ := List.mem_map.mp v
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ (fun _ : Fin 1 => kappa)) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
        Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (atRanks (prepared i))
  exact t.facts _ v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
