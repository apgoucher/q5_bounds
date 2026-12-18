import Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse
import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # Paid ordinary inductions in the actual open head scope -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared Prepared.Bearing
open Atoms.Equation (Closed)
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

theorem ofSetup (Ω : List (HF.Formula 1))
    (k : Closed Γ (setupTheory (insert Ω))) : Inputs Γ := by
  have i := orderInputs (insert Ω)
  have eqs := i.equality
  exact ⟨⟨⟨k _ eqs.refl,k _ eqs.symm,k _ eqs.trans,k _ eqs.mem⟩,
    k _ i.meet,levelsOf (k _ i.levels)⟩,k _ (setupExt _),
    k _ (setupKept List.mem_cons_self),k _ (setupKept (.tail _ List.mem_cons_self))⟩

theorem headClosed (Ω : List (HF.Formula 1)) : Closed (HeadSite.expanded Ω) Ω := by
  have j₁ : Force.extend (shiftSlots 1 5) Ω (localAt Ω HeadSite.R) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ h)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt Ω HeadSite.R) (HeadSite.diagram Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j₃ : Force.extend (shiftSlots 14 5) (HeadSite.diagram Ω) (HeadSite.expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have c : Closed Ω Ω := fun _ h => h
  exact c.map (Force.comp j₁ (Force.comp j₂ j₃))

abbrev head (Ω : List (HF.Formula 1)) := HeadSite.expanded (setupTheory (insert Ω))

theorem atSetup (Ω : List (HF.Formula 1)) : Inputs (head Ω) :=
  ofSetup Ω (headClosed _)

theorem regulars {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 4)) 512 ∧ Pf Γ (regularF (j 6)) 512 ∧
      Pf Γ (.mem (j 4) (j 6)) 566 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₄ := Pin.reg (Given.left (Given.split k₄)) (by decide)
  have r₆ := Pin.reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have z : Pf Γ (.mem (j 4) (j 5)) 512 :=
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)
  have w : Pf Γ (.mem (j 5) (j 6)) 512 :=
    pad (Given.pf (Given.right (Given.split c₄))) (by decide)
  exact ⟨r₄,r₆,trans (HeadSite.PinBuild.ordinal r₆) w z⟩

theorem heights (Ω : List (HF.Formula 1)) :
    Pf (head Ω) (regularF 9) 896 ∧ Pf (head Ω) (regularF 11) 896 ∧
    Pf (head Ω) (.mem 9 11) 950 := by
  let P := rename HeadSite.graphSlots anchor
  have h : Pf (head Ω) P 384 := HeadSite.asAnchor (HeadSite.full _)
  have r := regulars (j:=HeadSite.graphSlots)
    (get (Γ:=P :: head Ω) (u:=P) (d:=0) List.mem_cons_self)
  exact ⟨r.1.inlineProof h,r.2.1.inlineProof h,r.2.2.inlineProof h⟩

theorem reverseAtHead (Ω : List (HF.Formula 1)) : Reverse (head Ω) 9 := by
  intro m Δ f j t ot m₀
  have r := carry j (heights Ω).1
  rw [renReg] at r
  have o := ordOfReg (t:=f 9) (Γ:=regularF (f 9) :: Δ) (get List.mem_cons_self)
  have g := ((atSetup Ω).map j).map (push Δ (regularF (f 9)))
  have u := g.atOrdinal (pad o (by decide))
  have a := u.right.right.atSlot t
  rw [rename,renOrd,rename,renIn] at a
  exact pad (ap (ap (a.pf.inlineProof r) ot) m₀) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
