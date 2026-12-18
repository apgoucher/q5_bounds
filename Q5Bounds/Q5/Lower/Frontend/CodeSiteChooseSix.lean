import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseWeak

/-! # The remaining two mixed conditions and their up and trigger clauses -/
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
open private completeEight from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEight
open private cap from Q5Bounds.Q5.Lower.Frontend.CodeSiteChoosePins

/-- The only conjuncts left here concern the mixed conditions or passage
from the smaller order to the larger one. -/
def lifts : HF.Formula 10 := andF Saved.upF Saved.triggerF

def Six : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle lifts) (rename lastMix lifts)

theorem sixDepth : depth Six ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  rw [fiveLaws,depth_and,depth_and,depth_and] at h
  simp only [Six,depth_and,depth_rename,depth]
  unfold lifts; omega

private theorem weakened {σ : Fin 10 → Fin n}
    (u : Given Γ (rename σ lifts) 72)
    (a : Pf Γ (rename σ Saved.weakerF) (2^233+20)) :
    Part Γ (rename σ threeLaws) (2^233+20) 24 := by
  rw [threeLaws,Line.rename_and]
  exact both (one a) (one (pad (Given.pf u) (by decide)))

private theorem completeSix {Γ : List (HF.Formula 21)}
    (i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (law : closedAtInput LowTag.law ∈ Ω) (v : Pf Γ Six 0) : Pf Γ mixes (2^236) := by
  have h := Given.mk v (sixDepth.trans (by decide))
  unfold Six at h
  have x := Given.right h
  have y := Given.right x
  obtain ⟨a,b⟩ := twoWeaker (g:=id) i law
  have z : Part Γ Eight (2^233+20) 96 :=
    both (one (pad (Given.pf (Given.left h)) (by decide))) (both
      (one (pad (Given.pf (Given.left x)) (by decide))) (both
      (weakened (σ:=middle) (Given.left y) a)
      (weakened (σ:=lastMix) (Given.right y) b)))
  have l : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) (Eight :: Γ) :=
    fun _ p => .tail _ (i _ p)
  have m := completeEight l (get List.mem_cons_self)
  exact pad (m.inlineProof (z (Order.fits (eightDepth.trans (by decide))))) (by decide)

attribute [local irreducible] mixes Six context setupTheory
theorem restoreSix {h : Nat}
    (law : closedAtInput LowTag.law ∈ Ω)
    (pins : Pf (context (setupTheory Ω)) (telescope 19 2 Six) h)
    (size : h ≤ 2^253-3307) :
    Pf (context (setupTheory Ω)) (telescope 19 2 mixes) (2^253-3304) := by
  let Δ := scope (k:=2) (setupTheory Ω) Six
  have i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Δ :=
    scopeExt (setupTheory Ω) (k:=2) Six
  have u : Pf Δ (rename id mixes) (2^236) := by
    rw [renameId]
    exact completeSix i law (get List.mem_cons_self)
  have r := cap (p:=mixes) mixesDepth
  have w := closeBlock (r:=19) (m:=2) (u:=mixes) (f:=id) u ((Nat.le_add_right _ 64).trans r)
  exact pad (openBlock (n:=19) (m:=2) (u:=Six) (v:=telescope 19 2 mixes)
    (pad pins size) w (cap (p:=Six) sixDepth) r) (by decide)

private theorem lowTagLaw (Ω : List (HF.Formula 1)) :
    closedAtInput LowTag.law ∈ initial Ω := by
  have k : closedAtInput LowTag.law ∈ Search.Reflection.Operation.Forward.Joint.full
      (Search.Reflection.Operation.Forward.Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ List.mem_cons_self)))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))

theorem chooseWithSix {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (pins : Pf (context (Lookup.target Ω)) (telescope 19 2 Six) h)
    (size : h ≤ 2^253-3307) :
    Pf (Line.acceptable :: Lookup.target Ω) (chosen HeadSite.R) (2^253-2048) :=
  chooseForLookup law graph (restoreSix (lowTagLaw Ω) pins size) le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
