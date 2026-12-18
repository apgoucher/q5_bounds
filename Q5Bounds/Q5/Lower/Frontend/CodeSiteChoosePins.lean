import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose

/-! # Reinstalling the two restriction squares at the actual chosen conditions -/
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

def fiveLaws : HF.Formula 10 :=
  andF Saved.weakerF <| andF Saved.monoF <| andF Saved.downF <|
    andF Saved.upF Saved.triggerF

def twoPins : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle fiveLaws) (rename lastMix fiveLaws)

theorem fiveDepth : depth fiveLaws ≤ 120 := by
  have h := Saved.sixDepth
  rw [Saved.six,depth_and,depth_and] at h
  rw [fiveLaws,depth_and]; omega

theorem pinDepth : depth twoPins ≤ 150 := by
  have h := fiveDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [twoPins,depth_and,depth_rename,depth]; omega

private theorem insertSquare {σ : Fin 10 → Fin n}
    (u : Given Γ (rename σ fiveLaws) 72)
    (a : Pf Γ (rename σ Saved.commuteF) (2^105+72)) :
    Part Γ (rename σ Saved.six) (2^105+72) 48 := by
  unfold fiveLaws at u
  rw [Saved.six,Line.rename_and,Line.rename_and]
  exact both (one (pad (Given.pf (Given.left (Given.split u))) (by decide)))
    (both (one a) (one (pad (Given.pf (Given.right (Given.split u))) (by decide))))

private theorem completePair {Γ : List (HF.Formula 21)}
    (i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (v : Pf Γ twoPins 0) : Pf Γ mixes (2^105+72+120) := by
  have h := Given.mk v (pinDepth.trans (by decide))
  unfold twoPins at h
  have x := Given.right h
  have y := Given.right x
  obtain ⟨a,b⟩ := twoSquares (g:=id) i
  have z : Part Γ mixes (2^105+72) 120 :=
    both (one (pad (Given.pf (Given.left h)) (by decide))) (both
      (one (pad (Given.pf (Given.left x)) (by decide))) (both
      (insertSquare (σ:=middle) (Given.left y) a)
      (insertSquare (σ:=lastMix) (Given.right y) b)))
  exact z ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 mixesDepth) 24).trans (by decide))

private theorem cap {p : HF.Formula (19+2)} (h : depth p ≤ 150) :
    price (telescope 19 2 p)+64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega

attribute [local irreducible] mixes twoPins context setupTheory
theorem restorePair {h : Nat}
    (pins : Pf (context (setupTheory Ω)) (telescope 19 2 twoPins) h)
    (size : h ≤ 2^253-3307) :
    Pf (context (setupTheory Ω)) (telescope 19 2 mixes) (2^253-3304) := by
  let Δ := scope (k:=2) (setupTheory Ω) twoPins
  have i : Force.extend (shiftSlots 19 2) (context (setupTheory Ω)) Δ :=
    scopeExt (setupTheory Ω) (k:=2) twoPins
  have u : Pf Δ (rename id mixes) (2^105+72+120) := by
    rw [renameId]
    exact completePair i (get List.mem_cons_self)
  have r := cap (p:=mixes) mixesDepth
  have w := closeBlock (r:=19) (m:=2) (u:=mixes) (f:=id) u ((Nat.le_add_right _ 64).trans r)
  exact pad (openBlock (n:=19) (m:=2) (u:=twoPins) (v:=telescope 19 2 mixes)
    (pad pins size) w (cap (p:=twoPins) pinDepth) r) (by decide)

open Search.Reflection.Operation.Forward.Joint
theorem chooseWithPins {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (pins : Pf (context (Lookup.target Ω)) (telescope 19 2 twoPins) h)
    (size : h ≤ 2^253-3307) :
    Pf (Line.acceptable :: Lookup.target Ω) (chosen HeadSite.R) (2^253-2048) :=
  chooseForLookup law graph (restorePair (Ω:=initial Ω) pins size) le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
