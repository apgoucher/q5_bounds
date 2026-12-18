import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid

/-! # Reconstructing the full allocation from the eighteen remaining conjuncts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open GraphKit.Orders (cutF)
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private abbrev recoveredHeight : Nat := 2^100 + 2323

private theorem piece {Γ : List (HF.Formula 23)} {p : HF.Formula 23} {d : Nat}
    (h : Given Γ p d) (a : d ≤ recoveredHeight) : Part Γ p recoveredHeight 0 :=
  one (pad (Given.pf h) a)

namespace Saved

def six : HF.Formula 10 :=
  andF weakerF <| andF commuteF <|
    andF monoF <| andF downF <| andF upF triggerF

private theorem dropDepth {a b c d e : HF.Formula 10}
    (h : depth (andF a (andF b (andF c (andF d e)))) ≤ 120) :
    depth (andF b (andF c e)) ≤ 120 := by
  simp only [depth_and] at h ⊢
  omega

theorem sixDepth : depth six ≤ 120 :=
  dropDepth (a:=sourceF) (b:=weakerF) (c:=commuteF) (d:=validF)
    (e:=andF monoF <| andF downF <| andF upF triggerF) lawsDepth

private theorem restoreLaws {Γ : List (HF.Formula 23)} {σ : Fin 10 → Fin 23}
    (h : Given Γ (rename σ six) 168)
    (src : Pf Γ (rename σ sourceF) recoveredHeight)
    (val : Pf Γ (rename σ validF) recoveredHeight) :
    Part Γ (rename σ laws) recoveredHeight 96 := by
  unfold six at h
  have b := Given.right (Given.split h)
  have c := Given.right (Given.split b)
  rw [laws, Line.rename_and, Line.rename_and, Line.rename_and, Line.rename_and]
  exact both (one src) (both (piece (Given.left (Given.split h)) (by decide))
    (both (piece (Given.left (Given.split b)) (by decide))
      (both (one val) (piece c (by decide)))))

end Saved

namespace Five
open private depthEight cap from Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBlock

/-- Same four witnesses as in the full block. The two cut validity
laws for each mix follow from the retained tables. -/
def smallBlock : HF.Formula 23 :=
  andF (.mem 3 6) <| andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (rename middleSlots Saved.six) (rename lastSlots Saved.six)

theorem smallBlockDepth : depth smallBlock ≤ 500 := by
  apply depthEight
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (Orders.dep_cut ..).trans (by decide)
  · exact (depth_rename (two 1 20) NameTests.nameSet).le.trans NameTests.names_depth
  · exact (depth_rename (three 0 22 22) Checks.formula).le.trans (Checks.small.trans (by decide))
  · exact Nat.zero_le _
  · exact (depth_rename middleSlots Saved.six).le.trans (Saved.sixDepth.trans (by decide))
  · exact (depth_rename lastSlots Saved.six).le.trans (Saved.sixDepth.trans (by decide))

theorem smallBlockPrice : price (telescope 19 4 smallBlock) + 64 ≤ K :=
  cap smallBlockDepth

private theorem restoreEight {Γ : List (HF.Formula 23)}
    {A B C D E F G H G' H' : HF.Formula 23}
    (h : Pf Γ (andF A (andF B (andF C (andF D (andF E (andF F (andF G H))))))) 0)
    (u : depth (andF A (andF B (andF C (andF D (andF E (andF F (andF G H))))))) ≤ 500)
    (v : depth (andF A (andF B (andF C (andF D (andF E (andF F (andF G' H'))))))) ≤ 500)
    (x : Given Γ G 168 → Part Γ G' recoveredHeight 96)
    (y : Given Γ H 168 → Part Γ H' recoveredHeight 96) :
    Pf Γ (andF A (andF B (andF C (andF D (andF E (andF F (andF G' H')))))))
      (recoveredHeight + 264) := by
  have a := Given.mk h (u.trans (by decide))
  have b := Given.right a
  have c := Given.right b
  have d := Given.right c
  have e := Given.right d
  have f := Given.right e
  have g := Given.right f
  have z := both (piece (Given.left a) (by decide))
    (both (piece (Given.left b) (by decide))
    (both (piece (Given.left c) (by decide))
    (both (piece (Given.left d) (by decide))
    (both (piece (Given.left e) (by decide))
    (both (piece (Given.left f) (by decide)) (both (x (Given.left g)) (y (Given.right g))))))))
  exact z ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 v) 24).trans (by decide))

private theorem upgrade {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (context (setupTheory Ω)) Γ)
    (h : Pf Γ smallBlock 0) : Pf Γ block (recoveredHeight + 264) := by
  obtain ⟨r,s,t,u⟩ := PinBuild.fourLaws i
  exact restoreEight (A:=.mem 3 6) (B:=.mem 2 4) (C:=cutF 2 19 3)
    (D:=rename (two 1 20) NameTests.nameSet) (E:=inputAt 0 22) (F:=.mem 0 1)
    (G:=rename middleSlots Saved.six) (H:=rename lastSlots Saved.six)
    (G':=rename middleSlots Saved.laws) (H':=rename lastSlots Saved.laws)
    h smallBlockDepth blockDepth
    (fun a => Saved.restoreLaws (σ:=middleSlots) a r s)
    (fun b => Saved.restoreLaws (σ:=lastSlots) b t u)

/-- Supply the conclusion to `planOfBlock` with height bound `le_rfl`. -/
theorem restore {Ω : List (HF.Formula 1)} {h : Nat}
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 4 smallBlock) h)
    (height : h ≤ 2^253-3301) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  have x : Pf (scope (k:=4) (setupTheory Ω) smallBlock) (rename id block)
      (recoveredHeight + 264) := by
    rw [renameId]
    exact upgrade (scopeExt (setupTheory Ω) (k:=4) smallBlock) (get List.mem_cons_self)
  have z := closeBlock (r:=19) (m:=4) (f:=id) (u:=block) x
    ((Nat.le_add_right _ 64).trans blockPrice)
  exact pad (openBlock (n:=19) (m:=4) (u:=smallBlock) (v:=telescope 19 4 block)
    (pad allocation height) z smallBlockPrice blockPrice) (by decide)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
