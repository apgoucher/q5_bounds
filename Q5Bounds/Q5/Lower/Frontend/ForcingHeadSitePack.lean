import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack

/-! # Keeping the full graph during the existing two-pin construction -/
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
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

open Pin (P Witnesses fields args graphFields pinRows)
open Q5Bounds.Frontend.SetProof.Order (Equality)
open Order.Compose (Ground intersection Q)
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private matrixDepth criticalEq graphRoom chosenRoom
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Pin.wrap Pin.site from Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack

variable {n k d : Nat} {Γ Δ : List (HF.Formula n)}
  {g : Fin 19 → Fin n} {C S c : Fin n} {Ω : List (HF.Formula 1)}

/-- Only completed pin and site deductions are weakened. The schematic
rules in the supplied witnesses are used in their original context. -/
theorem pack (i : ∀ p, p ∈ Γ → p ∈ Δ)
    (w : Witnesses Γ g C S c) (h : Pf Δ (rename (graphFields g) matrix) 0) :
    Pf Δ (rename (fun _ => g 18) (chosen R)) (P+926) := by
  have l : depth (telescope 14 5 pins) ≤ 2^254-64 := by
    rw [telescopeDepth]
    exact (Nat.add_le_add_right pinsDepth _).trans (by decide)
  have p := Pin.wrap (r:=14) (m:=5)
    (one ((pinRows w.toSteps w.toTables).weaken i)) l
  have m : Part Δ (rename (fields g) data) (P+626) 48 := by
    rw [data,Line.rename_and,Line.rename_comp,Line.rename_and]
    exact both (one (pad h (by decide)))
      (both (one (pad (w.lastSets.weaken i) (by decide))) (one p))
  have r : Pf Δ (rename (args g) R) (P+770) :=
    Pin.wrap (r:=6) (m:=8) m (depth_R.trans (by decide))
  have v := (Pin.site w.toSteps w.lastSets).weaken i
  have chk : Pf Δ (rename (args g) (inputAt 4 5)) P := by
    rw [inputAt,Line.rename_comp,SetArithmetic.three_map]
    exact w.check.weaken i
  have b : Part Δ (rename (args g) (bearing R)) (P+770) 96 := by
    simp only [bearing,Line.rename_and]
    exact both (one (pad v (by decide))) (both (one (pad chk (by decide)))
      (both (one (pad (w.vq.weaken i) (by decide)))
        (both (one (pad (w.live.weaken i) (by decide))) (one r))))
  have cap : depth (telescope 1 5 (bearing R)) ≤ 2^254-64 := by
    rw [telescopeDepth]
    exact (Nat.add_le_add_right (bearingSize small) _).trans (by decide)
  have a := Pin.wrap (r:=1) (m:=5) b cap
  have e : args g ∘ shiftSlots 1 5 = fun _ => g 18 := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  rw [e] at a
  exact a

/-- The complete matrix is available when packing. The old anchor
context remains literally the tail of this context. -/
def retained (Ω : List (HF.Formula 1)) :=
  rename Fin.castSucc matrix :: withGraph Ω

private theorem discharge {v : HF.Formula 1}
    (graph : closedAtInput Critical.graph ∈ Ω)
    (cap : price v + 64 ≤ K)
    (body : Pf (retained Ω) (rename (shiftSlots 1 8) v) (2^253-2800)) :
    Pf (Line.acceptable :: Ω) v (2^253-2048) := by
  rw [criticalEq] at graph
  have h : Pf (Line.acceptable :: Ω) (telescope 1 8 (rename Fin.castSucc matrix)) 0 :=
    get (.tail _ graph)
  let Δ := rename Fin.castSucc matrix :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 8))
  have x : Pf Δ (rename Fin.castSucc matrix) 0 := get List.mem_cons_self
  have b : Pf (rename Fin.castSucc anchor :: Δ) (rename (shiftSlots 1 8) v)
      (2^253-2800) := by
    apply body.weaken
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .tail _ List.mem_cons_self
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hw)
  exact pad (openBlock (n:=1) (m:=8) (u:=rename Fin.castSucc matrix)
    (v:=v) h (b.inlineProof (projectGraph x)) (graphRoom matrixDepth) cap) (by decide)

def scope (Ω : List (HF.Formula 1)) {k : Nat} (u : HF.Formula (9+k)) :=
  u :: (retained Ω).map (rename (shiftSlots 9 k))

private theorem retainScope {u : HF.Formula (9+k)} :
    ∀ p, p ∈ Pin.scope Ω u → p ∈ scope Ω u := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_cons_self
  · exact .tail _ (.tail _ hp)

private theorem useAllocation {u : HF.Formula (9+k)} {v : HF.Formula 1} {z : Fin (9+k)}
    (allocation : Pf (withGraph Ω) (telescope 9 k u) d)
    (size : price (telescope 9 k u) + 64 ≤ K)
    (height : max d (P+926+k*48)+3 ≤ 2^253-2800)
    (input : z = shiftSlots 9 k 8)
    (body : Pf (scope Ω u) (rename (fun _ => z) v) (P+926))
    (cap : price v + 64 ≤ K) : Pf (retained Ω) (rename (shiftSlots 1 8) v) (2^253-2800) := by
  have goal : Pf (scope Ω u)
      (rename (shiftSlots 9 k) (rename (shiftSlots 1 8) v)) (P+926) := by
    rw [Line.rename_comp]
    have f : shiftSlots 9 k ∘ shiftSlots 1 8 = fun _ => z := by
      rw [input]
      funext j
      exact Fin.cases rfl (fun x => x.elim0) j
    rw [f]
    exact body
  have sm : price (rename (shiftSlots 1 8) v) + 64 ≤ K := by
    rw [price,depth_rename]
    exact cap
  have a : Pf (retained Ω) (telescope 9 k u) d :=
    allocation.weaken fun _ h => .tail _ h
  exact pad (openBlock (n:=9) (m:=k) (u:=u)
    (v:=rename (shiftSlots 1 8) v) a goal size sm) height

/-- The premises and costs of Pin.choose suffice unchanged. Both
the intermediate head and both pins refer to the original allocation. -/
theorem choose {u : HF.Formula (9+k)} {g : Fin 19 → Fin (9+k)} {C S c : Fin (9+k)}
    (graph : closedAtInput Critical.graph ∈ Ω)
    (eq : Equality Ω) (meet : closedAtInput intersection ∈ Ω)
    (lev : closedAtInput (Foundation.close (Line.Ground.inductionF Q)) ∈ Ω)
    (allocation : Pf (withGraph Ω) (telescope 9 k u) d)
    (size : price (telescope 9 k u) + 64 ≤ K)
    (height : max d (P+926+k*48)+3 ≤ 2^253-2800)
    (slots : graphFields g = shiftSlots 9 k ∘ Fin.castSucc)
    (input : g 18 = shiftSlots 9 k 8)
    (build : Ground (Pin.scope Ω u) → Pf (Pin.scope Ω u) (rename (graphFields g) anchor) 0 →
      Witnesses (Pin.scope Ω u) g C S c) :
    Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048) := by
  have i : Force.extend (shiftSlots 9 k) (withGraph Ω) (Pin.scope Ω u) :=
    fun _ a => .tail _ (List.mem_map_of_mem a)
  have a : Pf (Pin.scope Ω u) (rename (graphFields g) anchor) 0 := by
    rw [slots,←Line.rename_comp]
    exact get (i _ List.mem_cons_self)
  have m : Pf (scope Ω u) (rename (graphFields g) matrix) 0 := by
    rw [slots,←Line.rename_comp]
    exact get (.tail _ (List.mem_map_of_mem List.mem_cons_self))
  have w := build ((Pin.ground eq meet lev).map i) a
  have v := pack (retainScope (Ω:=Ω) (u:=u)) w m
  have cap := chosenRoom small
  exact discharge graph cap (useAllocation allocation size height input v cap)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
