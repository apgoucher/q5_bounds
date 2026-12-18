import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankListing
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents

/-! # The two specific levels and the last forcing order

The lower index is the critical point, and the upper height is the last
one in the same graph. We use the level named in its last free slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open GraphKit.Orders (regularF carrierF)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (graphSlots expanded)
open Measure.Pinned (targetSite)
open Order.Compose (Ground trans)
open Order.Compose.Joint.Ordinals (regulars)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right
  Order.Given.split from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private FamilySite.omegaField from Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteGraph

structure Bounds (Γ : List (HF.Formula n)) (κ L b : Fin n) (d : Nat) : Prop where
  lower : Pf Γ (regularF κ) d
  levelAt : Pf Γ (level κ L) d
  upper : Pf Γ (regularF b) d
  rise : Pf Γ (.mem κ b) d
  low : Pf Γ (FamilySite.above κ) d
  high : Pf Γ (ex (level b.succ 0)) d

private theorem read {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Bounds Γ (j 1) (j 7) (j 6) 6000 := by
  obtain ⟨lo,lv⟩ := Prepared.Bearing.HeadSite.PinBuild.firstData h
  obtain ⟨_,hi,bc⟩ := regulars h
  have o := Prepared.Bearing.HeadSite.PinBuild.ordinal hi
  have g := Order.Given.left (Order.Given.split (Order.Given.mk h
    ((depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))))
  have stage := Order.Given.left (Order.Given.split (Order.Given.left (Order.Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at stage
  have st : Pf Γ (rename (fun _ => j 1) GraphKit.stage) 5000 :=
    pad (Order.Given.pf (Order.Given.left (Order.Given.split stage))) (by decide)
  have tail := Order.Given.right (Order.Given.split g)
  have c := Order.Given.left (Order.Given.split tail)
  have c₂ := Order.Given.right (Order.Given.split c)
  have c₃ := Order.Given.right (Order.Given.split c₂)
  have l {x y : Fin 8} {d e : Nat} (q : Pf Γ (.mem (j y) (j 6)) d)
      (v : Order.Given Γ (rename j (.mem x y)) e) := trans o q (Order.Given.pf v)
  have d₃ := l (y:=4) bc (Order.Given.left (Order.Given.split c₃))
  have d₂ := l d₃ (Order.Given.left (Order.Given.split c₂))
  have d₁ := l d₂ (Order.Given.left (Order.Given.split c))
  have fixed := Order.Given.right (Order.Given.split (Order.Given.right (Order.Given.split tail)))
  have nums := Order.Given.pf (Order.Given.left (Order.Given.split
    (Order.Given.right (Order.Given.split fixed))))
  rw [FamilySite.omegaField] at nums
  have top := NameLevel.ofStage st (pad o (by decide)) (pad d₁ (by decide))
  exact ⟨pad lo (by decide),pad lv (by decide),pad hi (by decide),pad d₁ (by decide),
    pad nums (by decide),pad top.pf (by decide)⟩

theorem bounds (Ω : List (HF.Formula 1)) : Bounds (expanded Ω) 6 12 11 6384 := by
  let P := rename graphSlots anchor
  have h : Pf (expanded Ω) P 384 := Prepared.Bearing.HeadSite.asAnchor
    (Prepared.Bearing.HeadSite.full _)
  have a := read (j:=graphSlots) (get (Γ:=P :: expanded Ω) List.mem_cons_self)
  exact ⟨a.lower.inlineProof h,a.levelAt.inlineProof h,a.upper.inlineProof h,
    a.rise.inlineProof h,a.low.inlineProof h,a.high.inlineProof h⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
