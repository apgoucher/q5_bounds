import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedMix

/-! # Setup after opening all five order tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private discharge from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePack
open private chosenRoom from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open Pin (P)
open Order.Compose (Ground)
namespace Five
variable {k h : Nat} {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1}
  {u : HF.Formula (19+k)} {d q N z : Fin (19+k)}

/-- Any auxiliary witnesses for conditions or names can be opened
after all five pairs have been introduced. -/
def scope (Ω : List (HF.Formula 1)) {k : Nat} (u : HF.Formula (19+k)) :=
  u :: (context Ω).map (rename (shiftSlots 19 k))

theorem scopeExt (Ω : List (HF.Formula 1)) (u : HF.Formula (19+k)) :
    Force.extend (shiftSlots 19 k) (context Ω) (scope Ω u) :=
  fun _ a => .tail _ (List.mem_map_of_mem a)

theorem groundAt (Ω : List (HF.Formula 1)) :
    Ground (context (setupTheory Ω)) := by
  have i : Force.extend (shiftSlots 9 10) (withGraph (setupTheory Ω))
      (context (setupTheory Ω)) := fun _ a => extension _ _ (.tail _ a)
  exact (Pin.ground (orderInputs Ω).equality (orderInputs Ω).meet
    (orderInputs Ω).levels).map i

private theorem dischargePairs {v : HF.Formula 1}
    (allocation : Pf (context Ω) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (body : Pf (scope Ω u) (rename (fun _ => shiftSlots 19 k 18) v) (P+974))
    (cap : price v + 64 ≤ K) :
    Pf (retained Ω) (rename (shiftSlots 1 8) v) (2^253-2800) := by
  let p := rename (shiftSlots 1 8) v
  have a : price p + 64 ≤ K := by
    dsimp only [p]
    rw [price,depth_rename]
    exact cap
  have b : price (rename (shiftSlots 9 10) p) + 64 ≤ K := by
    rw [price,depth_rename]
    exact a
  have w : Pf (scope Ω u)
      (rename (shiftSlots 19 k) (rename (shiftSlots 9 10) p)) (P+974) := by
    simp only [p,Line.rename_comp]
    have e : shiftSlots 19 k ∘ shiftSlots 9 10 ∘ shiftSlots 1 8 =
        fun _ => shiftSlots 19 k 18 := by
      funext j
      exact Fin.cases rfl (fun x => x.elim0) j
    rw [e]
    exact body
  have r := openBlock (n:=19) (m:=k) (u:=u) (v:=rename (shiftSlots 9 10) p)
    allocation w size b
  exact pad (eliminate a (pad r height)) (by decide)

/-- The four designated outputs are the two mixes, the name domain and
the check name. No hypotheses about table construction are required. -/
theorem choose
    (graph : closedAtInput Critical.graph ∈ Ω)
    (gnd : Ground (context Ω))
    (allocation : Pf (context Ω) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (build : Ground (scope Ω u) →
      Pf (scope Ω u) (rename (graphMap (shiftSlots 19 k)) anchor) 0 →
      Pf (scope Ω u) (rename (graphMap (shiftSlots 19 k)) matrix) 0 →
      All (scope Ω u) (shiftSlots 19 k) →
      Remaining (scope Ω u) (shiftSlots 19 k) d q N z) :
    Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048) := by
  have i := scopeExt Ω u
  obtain ⟨a,b⟩ := graphFacts i
  have g := gnd.map i
  have v := complete i g (build g a b (tables i))
  have cap := chosenRoom small
  exact discharge graph cap (dischargePairs allocation size height v cap)

def setupPlan
    (graph : closedAtInput Critical.graph ∈ Ω)
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 k u) h)
    (size : price (telescope 19 k u) + 64 ≤ K)
    (height : max h (P+974+k*48)+3 ≤ 2^253-3295)
    (build : Ground (scope (setupTheory Ω) u) →
      Pf (scope (setupTheory Ω) u) (rename (graphMap (shiftSlots 19 k)) anchor) 0 →
      Pf (scope (setupTheory Ω) u) (rename (graphMap (shiftSlots 19 k)) matrix) 0 →
      All (scope (setupTheory Ω) u) (shiftSlots 19 k) →
      Remaining (scope (setupTheory Ω) u) (shiftSlots 19 k) d q N z)
    (stages : Prepared.Stages Δ G)
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded (setupTheory Ω)) (atHead s) (floorHeight-630)) :
    SitePlan (setupTheory Ω) :=
  plan stages (choose (setupKept graph) (groundAt Ω) allocation size height build) sm prove

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
