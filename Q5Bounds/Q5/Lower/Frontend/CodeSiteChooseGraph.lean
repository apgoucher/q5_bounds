import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCut

/-! # The two graph squares, before either pin is chosen

The first source cut lies in the fixed level. For the other cut,
the image of P_u is P_v by reflection and uniqueness of the carrier
description. Downward closure of the graph supplies every member image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry image)
open GraphKit.Orders (cutF dep_cut)
variable {e p q a y u v t : Fin n} {σ : Fin 10 → Fin n}

open Measure.Pinned (downward)
open private Measure.Pinned.selectClause
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistry
open private Prepared.Bearing.matrixDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Given Given.mk Given.split Given.pf Given.size Given.left Given.right
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

private def fixes (e A : Fin n) :=
  HF.Formula.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))

private structure Arrows (Γ : List (HF.Formula n)) (j : Fin 8 → Fin n) : Prop where
  gr : Registry Γ (j 0)
  fixed : Pf Γ (fixes (j 0) (j 7)) 512
  down : Pf Γ (downward (j 0)) 512
  first : Pf Γ (entry (j 0) (j 1) (j 3)) 512
  second : Pf Γ (entry (j 0) (j 2) (j 5)) 512

private theorem arrows {j : Fin 8 → Fin n} (h : Pf Γ (rename j matrix) 0) :
    Arrows Γ j := by
  have a := Given.mk h ((depth_rename j matrix).le.trans (Prepared.Bearing.matrixDepth.trans (by decide)))
  have b := Given.right (Given.split a)
  have c := Given.right (Given.split b)
  have r := Given.left (Given.split c)
  have d := Given.right (Given.split c)
  have s := Given.left (Given.split d)
  have e := Given.right (Given.split d)
  have u := Given.right (Given.split e)
  have v := Given.right (Given.split u)
  have t := Given.right (Given.split v)
  rw [Premise.atIndex, Line.rename_comp] at t
  refine ⟨?_, pad (Given.pf (Given.right (Given.split s))) (by decide),
    pad (Given.pf (Given.left (Given.split v))) (by decide),
    pad (Given.pf (Given.left (Given.split r))) (by decide),
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split r))))) (by decide)⟩
  constructor
  intro cl m
  have z := Measure.Pinned.selectClause (e:=j 0) (Given.pf t)
    ((depth_rename ..).ge.trans (Given.size t)) m
  rw [tests.count] at z
  exact pad z (by decide)

private theorem fixedImages (h : Pf Γ (fixes e N) 512) : Images Γ e N := by
  intro m Δ g i a m₀
  have z : Pf Δ (fixes (g e) (g N)) 512 := carry i h
  have r := Hit.mk z (show depth (fixes (g e) (g N)) ≤ 430 from of_decide_eq_true rfl)
  have k : Pf Δ (entry (g e) a a) (2^100+2331) := ((r.atSlot a).ap m₀).pf
  exact pad (Deriv.exI (p:=entry (g e).succ a.succ 0) a k (of_decide_eq_true rfl))
    (by decide)

private theorem carrierImages
    (h : Pf Γ (downward e) 512) (j : Pf Γ (entry e u v) (1024+587)) :
    Images Γ e u := by
  intro m Δ g i a m₀
  have z : Pf Δ (downward (g e)) 512 := carry i h
  have l : Pf Δ (entry (g e) (g u) (g v)) (1024+587) := carry i j
  have r := Hit.mk z (show depth (downward (g e)) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Δ ((entry (g e) (g u) (g v)).imp
      (.all (.imp (.mem 0 (g u).succ) (image (g e).succ 0)))) 516 :=
    (r.atSlot (g u)).atSlot (g v)
  have x : Hit Δ ((HF.Formula.mem a (g u)).imp (image (g e) a)) (1024+590) :=
    (b.ap l).atSlot a
  exact pad (x.ap m₀).pf (by decide)

private theorem eqs (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Measure.Pinned.Equality Γ := by
  have r := original i _ (.tail _ (setupExt Ω))
  rw [closedAtInput, Line.rename_comp, show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at r
  exact ⟨((groundAt Ω).map i).equality,r⟩

/-- These laws hold even with arbitrary values in the two mix positions. -/
theorem twoSquares {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ) :
    Pf Γ (rename (g ∘ middle) Saved.commuteF) (2^105+72) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.commuteF) (2^105+72) := by
  obtain ⟨h,v⟩ := graphFacts i
  have r := arrows (j:=graphMap (g ∘ shiftSlots 19 2)) v
  have t := tables i
  have E := eqs i
  have k := (groundAt Ω).map i
  obtain ⟨reg,lev⟩ := PinBuild.firstData h
  have src := PinBuild.source (σ:=g ∘ middle) k reg lev t.u.carrier
  have first := commute (σ:=g ∘ middle) r.gr E r.first
    (pad src (by decide)) (fixedImages r.fixed)
  have im := r.gr.maps E Measure.Pinned.carrierDef (h:=1024) (by decide)
    (pad r.second (by decide)) (pad t.u.carrier (by decide)) (pad t.v.carrier (by decide))
  have next := (PinBuild.threeCuts k h t).1.source (σ:=g ∘ lastMix)
  exact ⟨first,commute (σ:=g ∘ lastMix) r.gr E r.second next (carrierImages r.down im)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
