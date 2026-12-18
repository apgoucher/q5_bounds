import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGround
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalSeed
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower

/-! # The order laws supply an inductive set before the graph is closed -/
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

open Order.Compose.Joint.Simple (Inputs seed)
open Q5Bounds.Frontend.SetProof.Order (closed)
open GraphKit.Orders (regularF limitStage)
open private Order.Compose.Joint.Simple.limit
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Decide.NumberCases (cutSet Separate)

theorem exclusions (h : closed n NumberSetup.separation ∈ Γ) : Separate Γ := by
  intro m Δ f i X s
  exact Foundation.reopenAt (p:=ex (cutSet (1 : Fin 6) 2 0))
    (Fin.cases X (fun _ => s)) (by decide +kernel) (i _ h)

theorem fromOrder {x : Fin n} (e : Inputs Γ)
    (empty : closed n emptySet ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Atoms.Equation.Unions Γ) (o : Pf Γ (allAt x) 0) :
    Pf Γ (closed n NumberSetup.seed) (2^116) := by
  have t := Order.Compose.Joint.Simple.limit o
  rw [limitStage,Line.rename_and] at t
  have r : Pf Γ (regularF x) 48 := t.left.pf
  let j := Force.addContext Γ (regularF x)
  have k := seed (a:=x) (e.map j) (get (j _ empty))
    (fun i y => pad (Decide.Graph.adjoinExists (e.equality.map (Force.comp j i))
      (i _ (j _ pair)) (union.map (Force.comp j i)) y y) (by decide))
    (get List.mem_cons_self)
  exact pad (k.inlineProof r) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
