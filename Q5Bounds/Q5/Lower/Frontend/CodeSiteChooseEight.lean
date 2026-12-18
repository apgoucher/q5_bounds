import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins

/-! # Eight tests left for constructing the two mixed conditions

The membership of the final condition and its cut are followed by three
tests per lift. Monotonicity, downward projection and transport of the
source cut are proved from the retained tables and the graph. -/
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
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private completePair cap from Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins

def threeLaws : HF.Formula 10 :=
  andF Saved.weakerF (andF Saved.upF Saved.triggerF)

def Eight : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle threeLaws) (rename lastMix threeLaws)

theorem eightDepth : depth Eight ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  rw [fiveLaws,depth_and,depth_and,depth_and,depth_and] at h
  simp only [Eight,threeLaws,depth_and,depth_rename,depth]; omega

private theorem projectionPair {σ : Fin 10 → Fin n}
    (u : Given Γ (rename σ threeLaws) 72)
    (a : Pf Γ (rename σ Saved.monoF) (2^232+26))
    (b : Pf Γ (rename σ Saved.downF) (2^233+20)) :
    Part Γ (rename σ fiveLaws) (2^233+20) 72 := by
  unfold threeLaws at u
  rw [fiveLaws,Line.rename_and,Line.rename_and,Line.rename_and]
  exact both (one (pad (Given.pf (Given.left (Given.split u))) (by decide)))
    (both (one (pad a (by decide))) (both (one b)
      (one (pad (Given.pf (Given.right (Given.split u))) (by decide)))))

private theorem completeEight {Γ : List (HF.Formula 21)}
    (i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (v : Pf Γ Eight 0) : Pf Γ mixes (2^235) := by
  have h := Given.mk v (eightDepth.trans (by decide))
  unfold Eight at h
  have x := Given.right h
  have y := Given.right x
  obtain ⟨a,b⟩ := twoProjections (g:=id) i
  obtain ⟨u,w⟩ := twoDown (g:=id) i
  have z : Part Γ twoPins (2^233+20) 144 :=
    both (one (pad (Given.pf (Given.left h)) (by decide))) (both
      (one (pad (Given.pf (Given.left x)) (by decide))) (both
      (projectionPair (σ:=middle) (Given.left y) a u)
      (projectionPair (σ:=lastMix) (Given.right y) b w)))
  have l : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) (twoPins :: Γ) :=
    fun _ p => .tail _ (i _ p)
  have m := completePair l (get List.mem_cons_self)
  exact pad (m.inlineProof (z (Order.fits (pinDepth.trans (by decide))))) (by decide)

attribute [local irreducible] mixes Eight context setupTheory
theorem restoreEight {h : Nat}
    (pins : Pf (context (setupTheory Ω)) (telescope 19 2 Eight) h)
    (size : h ≤ 2^253-3307) :
    Pf (context (setupTheory Ω)) (telescope 19 2 mixes) (2^253-3304) := by
  let Δ := scope (k:=2) (setupTheory Ω) Eight
  have i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Δ :=
    scopeExt (setupTheory Ω) (k:=2) Eight
  have u : Pf Δ (rename id mixes) (2^235) := by
    rw [renameId]
    exact completeEight i (get List.mem_cons_self)
  have r := cap (p:=mixes) mixesDepth
  have w := closeBlock (r:=19) (m:=2) (u:=mixes) (f:=id) u ((Nat.le_add_right _ 64).trans r)
  exact pad (openBlock (n:=19) (m:=2) (u:=Eight) (v:=telescope 19 2 mixes)
    (pad pins size) w (cap (p:=Eight) eightDepth) r) (by decide)

open Search.Reflection.Operation.Forward.Joint
theorem chooseWithEight {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (pins : Pf (context (Lookup.target Ω)) (telescope 19 2 Eight) h)
    (size : h ≤ 2^253-3307) :
    Pf (Line.acceptable :: Lookup.target Ω) (chosen HeadSite.R) (2^253-2048) :=
  chooseForLookup law graph (restoreEight (Ω:=initial Ω) pins size) le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
