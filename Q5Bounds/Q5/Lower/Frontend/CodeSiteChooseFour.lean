import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedImage

/-! # Only membership, the common cut and the two trigger laws remain

The two ordinal inductions that move an edge back to the upper order
are the same rules already installed for the symmetry graph. -/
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

open Source.Forcing.Realize
open GraphKit.Orders (cutF)
open Search.Reflection.Operation.Forward.Joint
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private completeSix lowTagLaw from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSix
open private cap from Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins

def Four : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle Saved.triggerF) (rename lastMix Saved.triggerF)

theorem fourDepth : depth Four ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  rw [fiveLaws,depth_and,depth_and,depth_and,depth_and] at h
  simp only [Four,depth_and,depth_rename,depth]; omega

private theorem withUp {σ : Fin 10 → Fin n}
    (u : Given Γ (rename σ Saved.triggerF) 72)
    (a : Pf Γ (rename σ Saved.upF) (2^232+32)) :
    Part Γ (rename σ lifts) (2^232+32) 24 := by
  rw [lifts,Line.rename_and]
  exact both (one a) (one (pad (Given.pf u) (by decide)))

private theorem registeredClosed (i : Force.extend f (context (setupTheory Ω)) Γ)
    {p : HF.Formula 0} (law : closedAtInput p ∈ setupTheory Ω) :
    Order.closed n p ∈ Γ := by
  have t := original i _ (.tail _ law)
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at t
  exact t

private theorem completeFour {Γ : List (HF.Formula 21)}
    (i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (law : closedAtInput LowTag.law ∈ Ω)
    (left : closedAtInput GroundRules.left.sentence ∈ Ω)
    (right : closedAtInput GroundRules.right.sentence ∈ Ω)
    (v : Pf Γ Four 0) : Pf Γ mixes (2^237) := by
  have h := Given.mk v (fourDepth.trans (by decide))
  unfold Four at h
  have x := Given.right h
  have y := Given.right x
  have env : Order.Compose.Joint.Ordinals.Inputs Γ :=
    ⟨(groundAt Ω).map i, registeredClosed i (setupExt _),
     registeredClosed i (setupKept left), registeredClosed i (setupKept right)⟩
  obtain ⟨a,b⟩ := twoUp (r:=id) i env
  have z : Part Γ Six (2^232+32) 96 :=
    both (one (pad (Given.pf (Given.left h)) (by decide))) (both
      (one (pad (Given.pf (Given.left x)) (by decide))) (both
      (withUp (σ:=middle) (Given.left y) a)
      (withUp (σ:=lastMix) (Given.right y) b)))
  have l : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) (Six :: Γ) :=
    fun _ p => .tail _ (i _ p)
  have m := completeSix l law (get List.mem_cons_self)
  exact pad (m.inlineProof (z (Order.fits (sixDepth.trans (by decide))))) (by decide)

attribute [local irreducible] mixes Four context setupTheory
theorem restoreFour {h : Nat}
    (law : closedAtInput LowTag.law ∈ Ω)
    (left : closedAtInput GroundRules.left.sentence ∈ Ω)
    (right : closedAtInput GroundRules.right.sentence ∈ Ω)
    (pins : Pf (context (setupTheory Ω)) (telescope 19 2 Four) h)
    (size : h ≤ 2^253-3307) :
    Pf (context (setupTheory Ω)) (telescope 19 2 mixes) (2^253-3304) := by
  let Δ := scope (k:=2) (setupTheory Ω) Four
  have i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Δ :=
    scopeExt (setupTheory Ω) (k:=2) Four
  have u : Pf Δ (rename id mixes) (2^237) := by
    rw [renameId]
    exact completeFour i law left right (get List.mem_cons_self)
  have r := cap (p:=mixes) mixesDepth
  have w := closeBlock (r:=19) (m:=2) (u:=mixes) (f:=id) u ((Nat.le_add_right _ 64).trans r)
  exact pad (openBlock (n:=19) (m:=2) (u:=Four) (v:=telescope 19 2 mixes)
    (pad pins size) w (cap (p:=Four) fourDepth) r) (by decide)

private theorem ordinalRule {r : GroundRules.Rule} (Ω : List (HF.Formula 1))
    (i : r ∈ Symmetry.Image.graphRules) :
    closedAtInput r.sentence ∈ initial (Lookup.seedSelected [] Ω) := by
  apply keptInitial
  exact List.mem_append_right _ (GroundRules.installed
    (List.mem_append_left [] i)
    (Symmetry.Image.withInduction (Symmetry.Image.extraLaws (Lookup.seedAmbient Ω))))

theorem chooseWithFour {h : Nat}
    (law : closedAtInput domainLaw ∈ Lookup.seedSelected [] Ω)
    (graph : closedAtInput Critical.graph ∈ Lookup.seedSelected [] Ω)
    (pins : Pf (context (Lookup.target (Lookup.seedSelected [] Ω))) (telescope 19 2 Four) h)
    (size : h ≤ 2^253-3307) :
    Pf (Line.acceptable :: Lookup.target (Lookup.seedSelected [] Ω))
      (chosen HeadSite.R) (2^253-2048) :=
  chooseForLookup law graph (restoreFour (lowTagLaw _)
    (ordinalRule (r:=GroundRules.left) Ω (.tail _ List.mem_cons_self))
    (ordinalRule (r:=GroundRules.right) Ω (.tail _ (.tail _ List.mem_cons_self))) pins size) le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
