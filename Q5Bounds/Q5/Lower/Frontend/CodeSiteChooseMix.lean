import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCheck

/-! # Only the two mixed conditions and their transfer laws remain

At the last cut the membership of the first mix in its own carrier
is a theorem. The other three omitted fields come from the separate
name and numerical check construction. -/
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

open GraphKit.Orders (cutF)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

private def dropNames : Fin 23 → Fin 21 := Fin.cases 0 (Fin.cases 0 id)

def middle : Fin 10 → Fin 21 := dropNames ∘ middleSlots
def lastMix : Fin 10 → Fin 21 := dropNames ∘ lastSlots

/-- In the 21-slot scope, 0 is the final mix and 1 its cut at v.
The two six-law groups use exactly those positions. -/
def mixes : HF.Formula 21 :=
  andF (.mem 0 2) <| andF (cutF 0 17 1) <|
    andF (rename middle Saved.six) (rename lastMix Saved.six)

theorem mixesDepth : depth mixes ≤ 150 := by
  have l := Saved.sixDepth
  have r := Orders.dep_cut (0 : Fin 21) 17 1
  simp only [mixes,depth_and,depth_rename,depth]
  omega

private def addNames (g : Fin 21 → Fin n) (N z : Fin n) : Fin 23 → Fin n :=
  Fin.cases z (Fin.cases N g)

private theorem routes (g : Fin 21 → Fin n) (N z : Fin n) :
    addNames g N z ∘ middleSlots = g ∘ middle ∧
    addNames g N z ∘ lastSlots = g ∘ lastMix := by
  constructor
  all_goals
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (fun x => x.elim0)))))))))) i

private theorem firstValid {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (ok : Pf Γ (.mem (g 0) (g 2)) 24)
    (cut : Pf Γ (cutF (g 0) (g 17) (g 1)) 48) :
    Pf Γ (.mem (g 1) (g 4)) (2^101) := by
  let u := HF.Formula.mem (g 0) (g 2)
  let v := cutF (g 0) (g 17) (g 1)
  have r := (PinBuild.threeCuts ((groundAt Ω).map i) (graphFacts i).1 (tables i)).2.2
  have j : Force.extend id Γ (v :: u :: Γ) := by
    intro p h
    rw [renameId]
    exact .tail _ (.tail _ h)
  have z : Pf (v :: u :: Γ) u 0 := get (.tail _ List.mem_cons_self)
  have w : Pf (v :: u :: Γ) v 0 := get List.mem_cons_self
  have h := (r.map j).point (p:=g 0) (a:=g 1) z w
  exact pad ((h.inlineProof (extra u cut)).inlineProof ok) (by decide)

private theorem fullBlock {g : Fin 21 → Fin n} {z : Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (a : Pf Γ (rename g mixes) 0) (dom : Pf Γ (names N (g 18)) 0)
    (check : Pf Γ (inputAt z (g 20)) 0) (live : Pf Γ (.mem z N) 0) :
    Pf Γ (rename (addNames g N z) smallBlock) (2^101+144) := by
  have h := Given.mk a ((depth_rename ..).le.trans (mixesDepth.trans (by decide)))
  simp only [mixes,Line.rename_and,rename,renCut,Line.rename_comp] at h
  have x := Given.pf (Given.left h)
  have y := Given.pf (Given.left (Given.right h))
  have t := Given.pf (Given.right (Given.right h))
  have u := firstValid i x y
  have v : Part Γ (rename (addNames g N z) smallBlock) (2^101) 144 := by
    obtain ⟨l,r⟩ := routes g N z
    simp only [smallBlock,Line.rename_and,rename,renCut,Line.rename_comp,l,r,
      inputAt,SetArithmetic.two_map,SetArithmetic.three_map]
    exact both (one u) (both (one (pad x (by decide))) (both (one (pad y (by decide)))
      (both (one (pad dom (by decide))) (both (one (pad check (by decide)))
      (both (one (pad live (by decide))) (one (pad t (by decide))))))))
  exact v (by rw [price,depth_rename]; have := smallBlockDepth; unfold K; omega)

private theorem cap₂ {p : HF.Formula (19+2)} (hp : depth p ≤ 150) :
    price (telescope 19 2 p) + 64 ≤ K := by
  rw [price,telescopeDepth]; unfold K; omega

private theorem cap₄ {p : HF.Formula (19+4)} (hp : depth p ≤ 500) :
    depth (rename (shiftSlots 19 2) (telescope 19 4 p)) ≤ 1000 := by
  rw [depth_rename,telescopeDepth]; omega

attribute [local irreducible] mixes smallBlock block context setupTheory
theorem allocate {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (context (setupTheory Ω)) (telescope 19 4 block) (2^253-3298) := by
  refine restore (Ω:=Ω) (h:=2^253-3301) ?_ le_rfl
  have dm := cap₂ (p:=mixes) mixesDepth
  let Γ := context (setupTheory Ω)
  let Δ := mixes :: Γ.map (rename (shiftSlots 19 2))
  have i : Force.extend (shiftSlots 19 2) Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have goal := cap₄ (p:=smallBlock) smallBlockDepth
  refine pad (openBlock (n:=19) (m:=2) (u:=mixes) (v:=telescope 19 4 smallBlock)
    (e:=max Decide.J (2^101+144+4*12)+102) (pad mix height)
    (withChecked goal law i ?_) dm smallBlockPrice) (by decide)
  intro m Θ g j N z dom chk live
  have h : Pf Θ (rename g mixes) 0 := get (j _ List.mem_cons_self)
  have a := fullBlock (g:=g) (Force.comp i j) h dom chk live
  have v := closeBlock (r:=19) (m:=4) (u:=smallBlock) (f:=addNames g N z) a
    ((Nat.le_add_right _ 64).trans smallBlockPrice)
  rw [Line.rename_comp]
  have e : addNames g N z ∘ shiftSlots 19 4 = g ∘ shiftSlots 19 2 := by funext j; rfl
  rw [e] at v
  exact v

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
