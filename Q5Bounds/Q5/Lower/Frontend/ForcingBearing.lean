import Q5Bounds.Q5.Lower.Frontend.CodeLinkData
import Q5Bounds.Q5.Lower.Frontend.ForcingPinnedTest

/-! # Six free slots for a chosen site with both pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit

open private Link.graph_bound Link.upper Link.part from Q5Bounds.Q5.Lower.Frontend.CodeLinkData

/-- The graph, six stage indices and the initial level are the same
witnesses used by the graph premise. -/
def anchor : HF.Formula 8 :=
  andF (Premise.data Orders.both (Clause.laws tests.clauses)) <|
    andF (Premise.atIndex goodHead 1) <| andF (Premise.atIndex goodHead 3) <|
      andF (Premise.atIndex cofinalHeads 4) (Premise.atIndex cofinalHeads 6)

/-- Five extra slots hold B's carrier, D's carrier and order,
E's carrier and the condition projected to D. The common graph
is slot 5. The last condition and its carrier and order are 13–15. -/
def pins : HF.Formula 19 :=
  andF (rename (two 0 7) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 1 10) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 2 10) (Orders.setF Orders.edgeF)) <|
  andF (rename (two 3 9) (Orders.setF Orders.carrierF)) <|
  andF (Orders.cutF 13 10 4) <|
  andF (rename (Atomic.five 0 1 2 5 4) pinnedF)
       (rename (Atomic.five 3 14 15 5 13) pinnedF)

/-- The last order and name domain belong to the very height used
in the pin tests. -/
def terminal : HF.Formula 14 :=
  andF (rename (two 9 6) (Orders.setF Orders.carrierF)) <|
  andF (rename (two 10 6) (Orders.setF Orders.edgeF))
       (rename (two 11 6) NameTests.nameSet)

def firstEight : Fin 8 → Fin 14 := fun i => ⟨i.val,by omega⟩

private theorem anchorDepth : depth anchor ≤ 700 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  have b : depth Orders.both ≤ 580 := (Link.part Critical.stageDepth).1
  have g : depth goodHead ≤ 580 := (Link.part (Link.part Critical.stageDepth).2).1
  have h : depth cofinalHeads ≤ 580 := (Link.part (Link.part Critical.stageDepth).2).2
  have a := Link.graph_bound Orders.both (Clause.laws tests.clauses)
    b (d.trans (by decide))
  simp only [anchor,Premise.atIndex,depth_and,depth_rename]
  exact (Link.upper a (Link.upper g (Link.upper g (Link.upper h h)))).trans (by decide)

private theorem carrierDepth : depth (Orders.setF Orders.carrierF) ≤ 430 :=
  Orders.dep_set _ ((Orders.dep_relation (1 : Fin 2) 0 0).trans (by decide))

private theorem edgeDepth : depth (Orders.setF Orders.edgeF) ≤ 430 :=
  Orders.dep_set _ Orders.dep_edge

theorem pinsDepth : depth pins ≤ 460 := by
  have a := carrierDepth
  have b := edgeDepth
  have c := Orders.dep_cut (13 : Fin 19) 10 4
  have d := pinnedDepth
  simp only [pins,depth_and,depth_rename]
  omega

theorem terminalDepth : depth terminal ≤ 470 := by
  have a := carrierDepth
  have b := edgeDepth
  have c := NameTests.names_depth
  simp only [terminal,depth_and,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
