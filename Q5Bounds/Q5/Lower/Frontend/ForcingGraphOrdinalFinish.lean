import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSupplied
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalAbove

/-! # The first rank contains the natural numbers -/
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

open Order.Compose.Joint.Simple (above)

private theorem paid {p : HF.Formula 0} (h : p ∈ extraLaws) :
    Order.closed 1 p ∈ laws groundFrame :=
  .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem h)))))

/-- Use the regular ordinal itself to start the construction. In particular
the ground seed here is derived before we assume any set of all numbers. -/
theorem aboveAt : Pf (laws groundFrame) (belowAt 0) (2^224) := by
  have e := inputs groundEq
  have o : Pf (laws groundFrame) (allAt 0) 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have h := fromOrder e (paid (.head _)) (paid (.tail _ (.head _)))
    (paid (.tail _ (.tail _ (.head _)))) o
  let j := Force.addContext (laws groundFrame) (Order.closed 1 NumberSetup.seed)
  have a := above (x:=0) (e.map j)
    (exclusions (j _ (paid (.tail _ (.tail _ (.tail _ (.head _)))))))
    (get List.mem_cons_self)
    (j _ (paid (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (j _ (paid (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (Order.extra _ o)
  exact pad (a.inlineProof h) (by decide)

theorem aboveInitial (o : SmallOrder) :
    D scope (atGraph kappa GraphKit.Premise.aboveOmega) ceiling := by
  have u := aboveAt.transport le_rfl (withGround o)
  rw [belowAt,Line.read_ambient,Local.ambientRename] at u
  exact Stored.grow u

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
