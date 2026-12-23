import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedImage

/-! # Packaging the two pins and the final condition’s projection

The four witnesses are the two conditions, the name domain and the
checked input. The cut identifies the earlier condition as the
projection of the final one. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open Pin (P)
open GraphKit.Orders (cutF)
open Search.Reflection.Operation.Forward.Joint
open private Prepared.Part Prepared.both Prepared.one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Given Given.mk Given.left Given.right Given.pf from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
private theorem registeredClosed (i : Force.extend f (context (setupTheory Ω)) Γ)
    {p : HF.Formula 0} (law : closedAtInput p ∈ setupTheory Ω) :
    Order.closed n p ∈ Γ := by
  have t := original i _ (.tail _ law)
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at t
  exact t

/-- The last two mixed conditions carry the pins. The earlier
conditions and auxiliary levels have no free occurrences here. -/
def Four : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (Pin.test 10 4 5 12 1) (Pin.test 6 2 3 12 0)

theorem fourDepth : depth Four ≤ 150 := by
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [Four,Pin.test,depth_and,depth_rename,depth,pinnedDepthExact]; omega

namespace FourMix
def block : HF.Formula 23 :=
  andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (Pin.test 12 6 7 14 3) (Pin.test 8 4 5 14 2)

private theorem depthSeven {b c d e f g h : HF.Formula 23}
    (y : depth b ≤ 460) (z : depth c ≤ 460)
    (w : depth d ≤ 460) (i : depth e ≤ 460) (j : depth f ≤ 460)
    (k : depth g ≤ 460) (l : depth h ≤ 460) :
    depth (andF b (andF c (andF d (andF e (andF f (andF g h)))))) ≤ 500 := by
  simp only [depth_and]
  omega

theorem blockDepth : depth block ≤ 500 := by
  apply depthSeven
  · exact Nat.zero_le _
  · exact (Orders.dep_cut ..).trans (by decide)
  · exact (depth_rename (two 1 20) NameTests.nameSet).le.trans NameTests.names_depth
  · exact (depth_rename (three 0 22 22) Checks.formula).le.trans (Checks.small.trans (by decide))
  · exact Nat.zero_le _
  · exact (Pin.tiny 12 6 7 14 3).trans (by decide)
  · exact (Pin.tiny 8 4 5 14 2).trans (by decide)

private theorem cap {p : HF.Formula 23} (a : depth p ≤ 500) :
    price (telescope 19 4 p) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem blockPrice : price (telescope 19 4 block) + 64 ≤ K := cap blockDepth
theorem remainingOf {Γ : List (HF.Formula 23)} (a : Pf Γ block 0) :
    Remaining Γ (shiftSlots 19 4) 3 2 1 0 := by
  have b := Given.mk a (blockDepth.trans (by decide))
  unfold block at b
  have c := Given.right b
  have d := Given.right c
  have e := Given.right d
  have g := Given.right e
  have j := Given.right g
  exact ⟨pad (Given.pf (Given.left j)) (by decide),
    pad (Given.pf (Given.right j)) (by decide),
    pad (Given.pf (Given.left b)) (by decide),
    pad (Given.pf (Given.left c)) (by decide),pad (Given.pf (Given.left d)) (by decide),
    pad (Given.pf (Given.left e)) (by decide),pad (Given.pf (Given.left g)) (by decide)⟩

theorem remaining : Remaining (scope (k:=4) Ω block) (shiftSlots 19 4) 3 2 1 0 :=
  remainingOf (get List.mem_cons_self)

private def addNames (g : Fin 21 → Fin n) (N z : Fin n) : Fin 23 → Fin n :=
  Fin.cases z (Fin.cases N g)

private theorem fullBlock {g : Fin 21 → Fin n} {z : Fin n}
    (a : Pf Γ (rename g Four) 0) (dom : Pf Γ (names N (g 18)) 0)
    (check : Pf Γ (inputAt z (g 20)) 0) (live : Pf Γ (.mem z N) 0) :
    Pf Γ (rename (addNames g N z) block) (2^101+144) := by
  have h := Given.mk a ((depth_rename ..).le.trans (fourDepth.trans (by decide)))
  simp only [Four,Line.rename_and,rename,renCut,Pin.test,Line.rename_comp,Atomic.mapFive] at h
  have x := Given.pf (Given.left h)
  have y := Given.pf (Given.left (Given.right h))
  have t := Given.pf (Given.right (Given.right h))
  have v : Prepared.Part Γ (rename (addNames g N z) block) (2^101) 120 := by
    simp only [block,Line.rename_and,rename,renCut,Line.rename_comp,Pin.test,Atomic.mapFive,
      inputAt,SetArithmetic.two_map,SetArithmetic.three_map]
    exact Prepared.both (Prepared.one (pad x (by decide))) (Prepared.both (Prepared.one (pad y (by decide)))
      (Prepared.both (Prepared.one (pad dom (by decide))) (Prepared.both (Prepared.one (pad check (by decide)))
      (Prepared.both (Prepared.one (pad live (by decide))) (Prepared.one (pad t (by decide)))))))
  exact pad (v (by rw [price,depth_rename]; have := blockDepth; unfold K; omega)) (by decide)

private theorem cap₂ {p : HF.Formula (19+2)} (hp : depth p ≤ 150) :
    price (telescope 19 2 p) + 64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega

private theorem cap₄ {p : HF.Formula (19+4)} (hp : depth p ≤ 500) :
    depth (rename (shiftSlots 19 2) (telescope 19 4 p)) ≤ 1000 := by
  rw [depth_rename,telescopeDepth]; omega

attribute [local irreducible] Four block context setupTheory
theorem allocate {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 Four) h)
    (height : h ≤ 2^253-3304) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  have dm := cap₂ (p:=Four) fourDepth
  let Γ := context (setupTheory Ω)
  let Δ := Four :: Γ.map (rename (shiftSlots 19 2))
  have i : Force.extend (shiftSlots 19 2) Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have goal := cap₄ (p:=block) blockDepth
  refine pad (openBlock (n:=19) (m:=2) (u:=Four) (v:=telescope 19 4 block)
    (e:=max Decide.J (2^101+144+4*12)+102) (pad mix height)
    (withChecked goal law i ?_) dm blockPrice) (by decide)
  intro m Θ g j N z dom chk live
  have h : Pf Θ (rename g Four) 0 := get (j _ List.mem_cons_self)
  have a := fullBlock (g:=g) h dom chk live
  have v := closeBlock (r:=19) (m:=4) (u:=block) (f:=addNames g N z) a
    ((Nat.le_add_right _ 64).trans blockPrice)
  rw [Line.rename_comp]
  have e : addNames g N z ∘ shiftSlots 19 4 = g ∘ shiftSlots 19 2 := by funext j; rfl
  rw [e] at v
  exact v

end FourMix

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
  Five.choose (k:=4) (u:=FourMix.block) (d:=3) (q:=2) (N:=1) (z:=0)
    (setupKept (keptInitial graph)) (groundAt (initial (Lookup.seedSelected [] Ω)))
    (FourMix.allocate (keptInitial law) pins (size.trans (by decide))) FourMix.blockPrice
    (by unfold Pin.P; decide) (fun _ _ _ _ => FourMix.remaining)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
