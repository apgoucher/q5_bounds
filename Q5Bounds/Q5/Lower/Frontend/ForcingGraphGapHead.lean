import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapApply
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapOne

/-! # Reflecting a cofinal family of good heads below the critical point

For β below κ, the witness κ lies between β and the image λ. Use the
backward half of the binary movement law on the entire bounded
existential. This never calls for a preimage of the particular witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary bothWays registered emptyTail emptyProof renBinary)
open Force (Pf K pad ap get carry)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n h d : Nat} {Γ : List (HF.Formula n)} {E x y u v k l b : Fin n}

open Source.Forcing.Realize
open Premise (atIndex)
private def betweenF (x y k : Fin n) :=
  andF (.mem y k) (andF (.mem x y) (atIndex goodHead y))
private def orderedF (x y k : Fin n) :=
  andF (.mem x y) (andF (.mem y k) (atIndex goodHead y))

private theorem size (x y k : Fin n) :
    depth (betweenF x y k) ≤ 570 ∧ depth (orderedF x y k) ≤ 570 := by
  have t := Critical.goodHeadDepth
  simp only [betweenF,orderedF,depth_and,depth,Premise.atIndex,depth_rename]
  omega

private theorem betweenEq (x k : Fin n) :
    binary (boundedStage goodHead) x k = ex (betweenF x.succ 0 k.succ) := by
  simp only [binary,boundedStage,stageAbove,Line.rename_ex,Line.rename_and,rename,
    Line.rename_comp]
  rfl

private theorem introduce (b : Pf Γ (.mem x k) d) (t : Pf Γ (.mem k l) d)
    (g : Pf Γ (atIndex goodHead k) d) :
    Pf Γ (binary (boundedStage goodHead) x l) (d+60) := by
  have a := (size x k l).1
  unfold betweenF at a
  have i := b.andI g (capGap (by rw [depth_and] at a; omega))
  have j := t.andI i (capGap (a.trans (by decide)))
  rw [betweenEq]
  refine Deriv.exI k ?_ (capGap (by rw [depth_ex]; have := (size x.succ 0 l.succ).1; omega))
  simp only [betweenF,Line.rename_and,rename,renIndex]
  exact pad j (by omega)

private theorem exchange (b : Pf Γ (binary (boundedStage goodHead) x k) d) :
    Pf Γ (ex (orderedF x.succ 0 k.succ)) (d+200) := by
  rw [betweenEq] at b
  let Δ := betweenF x.succ 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pf Δ (betweenF x.succ 0 k.succ) 0 := get List.mem_cons_self
  obtain ⟨i,j⟩ := size x.succ 0 k.succ
  unfold betweenF at a i
  unfold orderedF at j
  have t := a.left (capGap (i.trans (by decide)))
  have e := a.right (capGap (i.trans (by decide)))
  rw [depth_and] at i j
  have low := e.left (capGap (by omega))
  have head := e.right (capGap (by omega))
  have pair := t.andI head (capGap (by omega))
  have order := low.andI pair (capGap (by rw [depth_and]; omega))
  have body : Pf Δ (rename Fin.succ (ex (orderedF x.succ 0 k.succ))) 132 := by
    rw [Line.rename_ex]
    refine Deriv.exI 0 ?_ (capGap (by rw [depth_ex,depth_rename]; unfold orderedF; rw [depth_and]; omega))
    simp only [orderedF,Line.rename_and,rename,renIndex]
    exact pad order (by decide)
  exact pad (b.exE body (fitsGap (by rw [depth_ex]; have := (size x.succ 0 k.succ).1; omega))
    (fitsGap (by rw [depth_ex]; have := (size x.succ 0 k.succ).2; omega))) (by omega)

/-- κ has arbitrarily high good heads below it.  Only the premises
at κ and the two actual edges are used by the reflected existential. -/
theorem cofinal
    (fixed : Pf Γ (.all (.imp (.mem 0 k.succ) (entry E.succ 0 0))) d)
    (mem : Pf Γ (.mem k l) d) (crit : Pf Γ (entry E k l) d)
    (head : Pf Γ (rename (fun _ => k) goodHead) d)
    (law : Pf Γ (registered E (.move (boundedStage goodHead))) d) :
    Pf Γ (rename (fun _ => k) cofinalHeads) (d+1000) := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun p h =>
    .tail _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have low : Pf Δ (.mem 0 k.succ) 0 := get List.mem_cons_self
  have ident : Pf Δ (.all (.imp (.mem 0 k.succ.succ) (entry E.succ.succ 0 0))) d :=
    carry i fixed
  have fix : Pf Δ ((HF.Formula.mem 0 k.succ).imp (entry E.succ 0 0)) (d+2) :=
    (ident.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have arrow := ap fix low
  have main : Pf Δ (entry E.succ k.succ l.succ) d := carry i crit
  have data := carry i law
  rw [registered,Line.rename_comp] at data
  have mv : Pf Δ (registered E.succ (.move (boundedStage goodHead))) d := data
  have h := carry i head
  rw [Line.rename_comp] at h
  have witness := introduce (x:=0) (k:=k.succ) (l:=l.succ) (pad low (Nat.zero_le d)) (carry i mem) h
  have s := boundedDepth _ (Critical.goodHeadDepth.trans (by decide))
  have a := applyTwo (s.trans (by decide)) mv arrow (pad main (by omega))
  have imp := a.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have out := exchange (ap imp witness)
  have z : Pf Γ (.all (.imp (.mem 0 k.succ) (ex (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ)))) (d+1000) := by
    refine out.impI.allI.enlarge ?_ (by omega)
    have : depth (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ) ≤ 570 := (size ..).2
    exact max_le (max_le le_rfl (capGap (by rw [depth,depth,depth_ex]; omega)))
      (capGap (by rw [depth,depth,depth,depth_ex]; omega))
  simp only [cofinalHeads,rename,Line.rename_ex,Line.rename_and,Line.rename_comp]
  exact z

theorem cofinalDouble {m : Fin n}
    (fixed : Pf Γ (.all (.imp (.mem 0 k.succ) (entry E.succ 0 0))) d)
    (mem : Pf Γ (.mem k l) d) (crit : Pf Γ (entry E k m) d) (next : Pf Γ (entry E m l) d)
    (head : Pf Γ (rename (fun _ => k) goodHead) d)
    (law : Pf Γ (registered E (.move (boundedStage goodHead))) d) :
    Pf Γ (rename (fun _ => k) cofinalHeads) (d+1000) := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun p h =>
    .tail _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  have low : Pf Δ (.mem 0 k.succ) 0 := get List.mem_cons_self
  have ident : Pf Δ (.all (.imp (.mem 0 k.succ.succ) (entry E.succ.succ 0 0))) d :=
    carry i fixed
  have fix : Pf Δ ((HF.Formula.mem 0 k.succ).imp (entry E.succ 0 0)) (d+2) :=
    (ident.allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have arrow := ap fix low
  have main : Pf Δ (entry E.succ k.succ m.succ) d := carry i crit
  have last : Pf Δ (entry E.succ m.succ l.succ) d := carry i next
  have data := carry i law
  rw [registered,Line.rename_comp] at data
  have mv : Pf Δ (registered E.succ (.move (boundedStage goodHead))) d := data
  have h := carry i head
  rw [Line.rename_comp] at h
  have witness := introduce (x:=0) (k:=k.succ) (l:=l.succ) (pad low (Nat.zero_le d)) (carry i mem) h
  have s := boundedDepth _ (Critical.goodHeadDepth.trans (by decide))
  have a := applyTwo (s.trans (by decide)) mv arrow (pad main (by omega))
  have imp := a.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a₂ := applyTwo (s.trans (by decide)) mv arrow (pad last (by omega))
  have imp₂ := a₂.right (capGap (by
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have out := exchange (ap imp (ap imp₂ witness))
  have z : Pf Γ (.all (.imp (.mem 0 k.succ) (ex (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ)))) (d+1000) := by
    refine out.impI.allI.enlarge ?_ (by omega)
    have : depth (orderedF (0 : Fin (n+1)).succ 0 k.succ.succ) ≤ 570 := (size ..).2
    exact max_le (max_le le_rfl (capGap (by rw [depth,depth,depth_ex]; omega)))
      (capGap (by rw [depth,depth,depth,depth_ex]; omega))
  simp only [cofinalHeads,rename,Line.rename_ex,Line.rename_and,Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
