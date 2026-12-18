import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectPoint
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsUse

/-! # Reading a common support bound at an actual selector -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open CollectBounds (atPair below Collected)
open PinBuild
open private Five.inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {index : Bool}

def someBound (index : Bool) (y θ : Fin n) :=
  ex (andF (.mem 0 θ.succ) (supportAt index y.succ θ.succ 0))

theorem someSize (index : Bool) (y θ : Fin n) : depth (someBound index y θ) ≤ 430 := by
  have z := supportSize index y.succ θ.succ 0
  simp only [someBound,depth_ex,depth_and,depth]
  omega

theorem carryStage {j : Fin n → Fin m} (u : Force.extend j Γ Δ)
    (h : Pf Γ (stageTest index θ) 0) : Pf Δ (stageTest index (j θ)) 0 := by
  cases index
  · have z := carry u h
    change Pf Δ (rename j (regularF θ)) 0 at z
    rw [renReg] at z
    exact z
  · have z := carry u h
    change Pf Δ (rename j (coordinateF θ)) 0 at z
    rw [renCoord] at z
    exact z

theorem regularOf (h : Pf Γ (stageTest index θ) 0) : Pf Γ (regularF θ) 24 := by
  cases index
  · exact pad h (by decide)
  · exact regularAt h

theorem imageBound (k : SupportData Γ B D s η δ)
    (test : Pf Γ (stageTest index θ) 0) (hy : Pf Γ (.mem y D) 144) :
    Hit Γ (someBound index y θ) 500 := by
  let P := HF.Formula.mem y D
  have h := (rawOfMember (extra P k.target) (p:=y) (get List.mem_cons_self)).pf.inlineProof hy
  have z := Hit.mk h (Order.Compose.small (depthRaw y))
  cases index
  · exact (z.ranksAt (regularOf test)).pad (by decide)
  · have a := z.fields.right.right.atSlot θ
    simp only [rename,renCoord,Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx] at a
    exact (a.ap test).pad (by decide)

private theorem solveAt (E : EqEnv Γ) (fn : Pf Γ (functional e) 168)
    (link : Pf Γ (entry e p y) 144) (low : Pf Γ (inLevelF p s) (2^200))
    (z : Hit Γ (someBound index y θ) 500)
    (c : Collected Γ (predicate index) (two e θ) s θ β) :
    Pf Γ (below (predicate index) (two e θ) β p) (2^231) := by
  let P := andF (.mem 0 θ.succ) (supportAt index y.succ θ.succ 0)
  let i := added P Γ
  let A := atPair (predicate index) (two e.succ θ.succ) p.succ 0
  let j := Joint.push (P :: Γ.map (rename Fin.succ)) A
  have v := produce (E.map i) (e:=e.succ) (p:=p.succ) (y:=y.succ)
    (carry i fn) (carry i link) z.opened.right
  have d := c (Force.comp i j) p.succ 0 (extra A (Rank.carryIn i low)) (extra A z.opened.left.pf)
  rw [SetArithmetic.two_map] at d
  have r := (d (get List.mem_cons_self)).inlineProof v
  refine pad (z.elim (p:=below (predicate index) (two e θ) β p) (e:=2000+2^230)
    ?_ (Order.Compose.small (CollectBounds.belowSize (size index) ..))) (by decide)
  rw [CollectBounds.renBelow,SetArithmetic.two_map]
  exact done r

private theorem transfer (layer : Rank.Layer Γ β)
    (link : Pf Γ (entry e p y) 144)
    (z : Pf Γ (below (predicate index) (two e θ) β p) (2^231)) :
    Hit Γ (supportAt index y θ β) (2^234) := by
  let Q := andF (.mem 0 β.succ) (atPair (predicate index) (Fin.succ ∘ two e θ) p.succ 0)
  let i := added Q Γ
  have h : Hit Γ (ex Q) (2^231) :=
    ⟨z,Order.Compose.small (CollectBounds.belowSize (size index) (two e θ) β p)⟩
  have t := h.opened.right.pf
  rw [SetArithmetic.two_map] at t
  have v := usePoint (layer.map i) h.opened.left.pf
    (e:=e.succ) (p:=p.succ) (y:=y.succ) (carry i link) t
  have sz := Order.Compose.small (supportSize index y θ β)
  refine ⟨pad (h.elim (p:=supportAt index y θ β) (e:=2^101) ?_ sz) (by decide),sz⟩
  rw [renSupported]
  exact done v

theorem covered (k : SupportData Γ B D s η δ) (fn : Pf Γ (functional e) 168)
    (test : Pf Γ (stageTest index θ) 0) (layer : Rank.Layer Γ β)
    (c : Collected Γ (predicate index) (two e θ) s θ β) :
    Covers Γ index B D η e θ β := by
  intro m Δ f i p y _ hp hy link
  let P := HF.Formula.mem p (f B)
  have z := k.map i
  have low := (Five.inRank (extra P z.source) (y:=p) (get List.mem_cons_self)).inlineProof hp
  have t : Collected Δ (predicate index) (f ∘ two e θ) (f s) (f θ) (f β) := c.map i
  rw [SetArithmetic.two_map] at t
  have r := solveAt z.laws.ground.equality (e:=f e) (carry i fn) link
    (pad low (by decide)) (imageBound z (carryStage i test) hy) t
  exact transfer (layer.map i) link r

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
