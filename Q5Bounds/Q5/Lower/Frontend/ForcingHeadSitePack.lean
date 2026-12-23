import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack

/-! # Packing the full graph matrix with both pin proofs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

open Pin (P Witnesses fields args graphFields pinRows)
open private Prepared.Part Prepared.both Prepared.one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private matrixDepth criticalEq graphRoom from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Pin.wrap Pin.site from Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack

variable {n : Nat} {Γ Δ : List (HF.Formula n)} {g : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

private theorem pinsRoom {u : HF.Formula 19} (d : depth u ≤ 460) :
    depth (telescope 14 5 u) ≤ 2^254-64 := by
  rw [telescopeDepth]
  exact (Nat.add_le_add_right d _).trans (by decide)

private theorem prepareData (i : ∀ p, p ∈ Γ → p ∈ Δ)
    (w : Witnesses Γ g) (h : Pf Δ (rename (graphFields g) matrix) 0) :
    Prepared.Part Δ (rename (fields g) data) (P+626) 48 := by
  have l := pinsRoom pinsDepth
  have p := Pin.wrap (r:=14) (m:=5)
    (Prepared.one ((pinRows w.toSteps w.toTables).weaken i)) l
  have m : Prepared.Part Δ (rename (fields g) data) (P+626) 48 := by
    rw [data,Line.rename_and,Line.rename_comp,Line.rename_and]
    exact Prepared.both (Prepared.one (pad h (by decide)))
      (Prepared.both (Prepared.one (pad (w.lastSets.weaken i) (by decide))) (Prepared.one p))
  exact m

private theorem prepareBearing (i : ∀ p, p ∈ Γ → p ∈ Δ)
    (w : Witnesses Γ g) (h : Pf Δ (rename (graphFields g) matrix) 0) :
    Prepared.Part Δ (rename (args g) (bearing R)) (P+770) 96 := by
  have m := prepareData i w h
  have r : Pf Δ (rename (args g) R) (P+770) :=
    Pin.wrap (r:=6) (m:=8) m (depth_R.trans (by decide))
  have v := (Pin.site w.toSteps w.lastSets).weaken i
  have chk : Pf Δ (rename (args g) (inputAt 4 5)) P := by
    rw [inputAt,Line.rename_comp,SetArithmetic.three_map]
    exact w.check.weaken i
  have b : Prepared.Part Δ (rename (args g) (bearing R)) (P+770) 96 := by
    simp only [bearing,Line.rename_and]
    exact Prepared.both (Prepared.one (pad v (by decide))) (Prepared.both (Prepared.one (pad chk (by decide)))
      (Prepared.both (Prepared.one (pad (w.vq.weaken i) (by decide)))
        (Prepared.both (Prepared.one (pad (w.live.weaken i) (by decide))) (Prepared.one r))))
  exact b

private theorem closeBearing {u : HF.Formula 6}
    (b : Prepared.Part Δ (rename (args g) (bearing u)) (P+770) 96)
    (sm : depth u ≤ 2^252) :
    Pf Δ (rename (fun _ => g 18) (chosen u)) (P+926) := by
  have cap : depth (telescope 1 5 (bearing u)) ≤ 2^254-64 := by
    rw [telescopeDepth]
    exact (Nat.add_le_add_right (bearingSize sm) _).trans (by decide)
  have a := Pin.wrap (r:=1) (m:=5) b cap
  have e : args g ∘ shiftSlots 1 5 = fun _ => g 18 := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  rw [e] at a
  exact a

/-- Weaken the completed pin and site deductions into the graph context. -/
theorem pack (i : ∀ p, p ∈ Γ → p ∈ Δ)
    (w : Witnesses Γ g) (h : Pf Δ (rename (graphFields g) matrix) 0) :
    Pf Δ (rename (fun _ => g 18) (chosen R)) (P+926) := by
  exact closeBearing (u:=R) (g:=g) (prepareBearing i w h) small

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

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
