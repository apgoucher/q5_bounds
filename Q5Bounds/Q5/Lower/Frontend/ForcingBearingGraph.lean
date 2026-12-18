import Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
import Q5Bounds.Q5.Lower.Frontend.ForcingBearing
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
import Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Recovering the graph fields of the chosen site at bounded cost -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (Holds rename holds_rename two three)
open GraphKit

open Force
open private Link.graph_bound from Q5Bounds.Q5.Lower.Frontend.CodeLinkData
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open Q5Bounds.Frontend.SetProof.Order
open private Given
    Given.mk
    Given.pf
    Given.left
    Given.right
    Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

variable {n d : Nat} {Γ : List (HF.Formula n)} {f : Fin 8 → Fin n}

def matrix := Premise.data dcStage (Clause.laws tests.clauses)

private theorem matrixDepth : depth matrix ≤ 680 := by
  have d := Clause.depth_laws (cs := tests.clauses) (D := 470) (K := 4)
    (fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩)
  rw [tests.count] at d
  exact Link.graph_bound _ _ Critical.stageDepth (d.trans (by decide))

private theorem project {x : Fin 8}
    (h : Given Γ (rename f (Premise.atIndex dcStage x)) d) :
    Pf Γ (rename f (Premise.atIndex Orders.both x)) (d+24) ∧
    Pf Γ (rename f (Premise.atIndex goodHead x)) (d+48) ∧
    Pf Γ (rename f (Premise.atIndex cofinalHeads x)) (d+48) := by
  simp only [Premise.atIndex,Line.rename_comp] at h ⊢
  have k := Given.split h
  have l := Given.split (Given.right k)
  exact ⟨Given.pf (Given.left k),Given.pf (Given.left l),Given.pf (Given.right l)⟩

private theorem cap {m : Nat} {p : HF.Formula m} (g : Fin m → Fin n)
    (h : depth p ≤ 700) : price (rename g p) ≤ K := by
  rw [price,depth_rename]
  unfold K
  omega

/-- The common graph supplies all six order tests, two arithmetic
head tests and two cofinality tests, keeping the same laws. -/
theorem projectGraph (h : Pf Γ (rename f matrix) 0) :
    Pf Γ (rename f anchor) 360 := by
  have a := Given.mk h
    ((depth_rename f matrix).le.trans (matrixDepth.trans (by decide)))
  have b := (Given.left (Given.split a))
  have u := project (Given.left (Given.split b))
  have c := (Given.right (Given.split b))
  have v := project (Given.left (Given.split c))
  have g := (Given.right (Given.split c))
  have w := project (Given.left (Given.split g))
  have i := (Given.right (Given.split g))
  have x := project (Given.left (Given.split i))
  have j := (Given.right (Given.split i))
  have y := project (Given.left (Given.split j))
  have z := project (Given.right (Given.split j))
  have enlarge {p : HF.Formula n} {k : Nat} (x : Pf Γ p k) (lt : k ≤ 192) :=
    one (pad x lt)
  have stages := both (enlarge u.1 (by decide)) (both (enlarge v.1 (by decide))
    (both (enlarge w.1 (by decide)) (both (enlarge x.1 (by decide))
    (both (enlarge y.1 (by decide)) (enlarge z.1 (by decide))))))
  have checks := both (enlarge u.2.1 (by decide)) (both (enlarge w.2.1 (by decide))
    (both (enlarge x.2.2 (by decide)) (enlarge z.2.2 (by decide))))
  have run : Part Γ (rename f anchor) 192 168 := by
    rw [anchor,Line.rename_and]
    have stage : Part Γ (rename f (Premise.stages Orders.both)) 192 120 := by
      simp only [Premise.stages,Line.rename_and]
      exact stages
    have base : Part Γ (rename f (Premise.data Orders.both (Clause.laws tests.clauses))) 192 144 := by
      rw [Premise.data,Line.rename_and]
      exact both stage (enlarge (Given.pf (Given.right (Given.split a))) (by decide))
    rw [Line.rename_and,Line.rename_and,Line.rename_and]
    exact both base checks
  exact run (cap f anchorDepth)

open private fivePrice from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

variable {Ω : List (HF.Formula 1)}

private theorem inContext {u : HF.Formula 8} :
    closedAtInput (ex (ex (ex (ex (ex (ex (ex (ex u)))))))) =
      telescope 1 8 (rename Fin.castSucc u) := by
  simp only [closedAtInput,telescope,Line.rename_ex]
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg ex
  apply congrArg (fun g => rename g u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem graphRoom {u : HF.Formula 8} (sm : depth u ≤ 680) :
    price (telescope 1 8 (rename Fin.castSucc u)) + 64 ≤ K := by
  rw [price,telescopeDepth,depth_rename]
  unfold K
  omega

/-- After the graph is opened, slot 8 is still the original input. -/
def withGraph (Ω : List (HF.Formula 1)) :=
  rename Fin.castSucc anchor :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8))

private theorem consume {p q : HF.Formula 8} {u : HF.Formula 1}
    (graph : telescope 1 8 (rename Fin.castSucc p) ∈ Ω) (size : depth p ≤ 680)
    (project' : ∀ {Δ : List (HF.Formula 9)}, Pf Δ (rename Fin.castSucc p) 0 →
      Pf Δ (rename Fin.castSucc q) 360)
    (room : price u + 64 ≤ K)
    (body : Pf (rename Fin.castSucc q :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8)))
      (rename (shiftSlots 1 8) u) (2^253-2800)) :
    Pf (Line.acceptable :: Ω) u (2^253-2048) := by
  have h : Pf (Line.acceptable :: Ω) (telescope 1 8 (rename Fin.castSucc p)) 0 :=
    get (.tail _ graph)
  let Δ := rename Fin.castSucc p :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8))
  have x : Pf Δ (rename Fin.castSucc q) 360 := project' (get List.mem_cons_self)
  have b : Pf (rename Fin.castSucc q :: Δ)
      (rename (shiftSlots 1 8) u) (2^253-2800) := by
    apply body.weaken
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hv)
  exact pad (openBlock (n := 1) (m := 8) (u := rename Fin.castSucc p)
    (v := u) h (b.inlineProof x) (graphRoom size) room) (by decide)

private theorem chosenRoom {w : HF.Formula 6} (sm : depth w ≤ 2^252) :
    price (chosen w) + 64 ≤ K := by
  rw [chosen]
  exact fivePrice (bearingSize sm)

private theorem criticalEq :
    closedAtInput Critical.graph = telescope 1 8 (rename Fin.castSucc matrix) := by
  have eq : Critical.graph = ex (ex (ex (ex (ex (ex (ex (ex matrix))))))) := rfl
  exact (congrArg closedAtInput eq).trans inContext

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
