import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData

/-! # Returning the bounded existential
Only the endpoints travel back along the graph. The witness furnished
on the right never needs an inverse image.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)

def between (x z R : Fin n) :=
  andF (.mem z R) (andF (.mem x z) (atIndex dcStage z))

private theorem onPair (x z : Fin n) :
    binary (stageAbove dcStage) z x = andF (.mem x z) (atIndex dcStage z) := by
  rw [binary,stageAbove,Line.rename_and,Line.rename_comp]
  rfl

theorem bounded (x R : Fin n) : binary (boundedStage dcStage) x R =
    ex (between x.succ 0 R.succ) := by
  simp only [binary,boundedStage,stageAbove,between,atIndex,Line.rename_ex,Line.rename_and,
    rename,Line.rename_comp]
  rfl

theorem betweenDepth (x z R : Fin n) : depth (between x z R) ≤ 600 := by
  have a := stageDepth
  simp only [between,atIndex,depth_and,depth,depth_rename]
  omega

private theorem inputDepth (E z x : Fin n) :
    depth (Measure.Pinned.ready (stageAbove dcStage) E z x) ≤ 620 := by
  have sz := stageDepth
  have k : depth (image E z) = 27 := rfl
  simp only [Measure.Pinned.ready,k,onPair,depth_and,atIndex,depth_rename,depth]
  omega

private theorem enter (s : Area Γ E W R l)
    (hx : Pf Γ (Measure.Pinned.ready (stageAbove dcStage) E z x) 0) :
    Pf Γ (ex (between x.succ 0 R.succ)) 90 := by
  have sz := inputDepth E z x
  rw [Measure.Pinned.ready,onPair] at sz hx
  have a := s.back (hx.left (capGap (sz.trans (by decide))))
  have b := hx.right (capGap (sz.trans (by decide)))
  have t : Pf Γ (between x z R) (max (0+24+3) (0+24)+24) :=
    a.andI b (capGap ((betweenDepth ..).trans (by decide)))
  apply pad (d:=max (0+24+3) (0+24)+24+12) _ (by decide)
  refine Deriv.exI z ?_ (capGap ?_)
  · simp only [between,Line.rename_and,renIndex,rename]
    exact t
  · rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)

private theorem bind (s : Area Γ E W R l)
    (w : Pf Γ (ex (Measure.Pinned.ready (stageAbove dcStage) E.succ 0 x.succ)) d) :
    Pf Γ (binary (boundedStage dcStage) x R) (d+150) := by
  let F := Measure.Pinned.ready (stageAbove dcStage) E.succ 0 x.succ
  let Ω := F :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ω := fun _ h => .tail _ (List.mem_map_of_mem h)
  have v := enter (x:=x.succ) (z:=0) (s.map i) (get (.head _))
  have b : Pf Ω (rename Fin.succ (binary (boundedStage dcStage) x R)) 90 := by
    rw [renBinary,bounded]
    exact v
  apply pad (w.exE b ?_ ?_) (by omega)
  · apply fitsGap
    rw [depth_ex]
    exact (Nat.add_le_add_right (inputDepth ..) _).trans (by decide)
  · apply fitsGap
    rw [bounded,depth_ex]
    exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)

theorem Area.over (s : Area Γ E W R l)
    (dom : Pf Γ (image E x) d) (p : Pf Γ (.mem x y) h) (q : Pf Γ (atIndex dcStage y) k) :
    Pf Γ (binary (boundedStage dcStage) x R) (max (max d h) k + 230) := by
  have sz := stageDepth
  have a : Pf Γ (binary (stageAbove dcStage) y x) (max h k + 24) := by
    rw [onPair]
    exact p.andI q (capGap (by simp only [depth_and,depth,atIndex,depth_rename]; omega))
  have b := pullOne (Q:=stageAbove dcStage)
    (by simp only [stageAbove,depth_and,depth,depth_rename];omega) s.reflect dom a
  exact pad (bind s b) (by omega)

theorem Area.backAcross (s : Area Γ E W R l)
    (xy : Pf Γ (entry E x y) d) (v : Pf Γ (binary (boundedStage dcStage) y R) k) :
    Pf Γ (ex (between x.succ 0 W.succ)) (max d k + 130) := by
  have a := stageDepth
  have sz : depth (boundedStage dcStage) ≤ 600 := by
    simp only [boundedStage,depth_ex,stageAbove,depth_and,depth,depth_rename]
    omega
  have f := applyTwo sz s.pass xy (pad s.left (Nat.zero_le _))
  have j := f.right (capGap (by simp only [binary,depth_and,depth,depth_rename]; omega))
  rw [← bounded]
  exact pad (ap j v) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
