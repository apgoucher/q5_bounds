import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRestrict

/-! # Universal source and target restrictions in any extension -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

variable {A : Fin n} {σ : Fin 10 → Fin n}

structure CutData (Γ : List (HF.Formula n)) (A B t s : Fin n) : Prop where
  ground : Ground Γ
  reg : Pf Γ (regularF t) 512
  big : Pf Γ (regularF s) 512
  lt : Pf Γ (.mem t s) 566
  left : Pf Γ (Pin.carrier A t) 48
  right : Pf Γ (Pin.carrier B s) 48

theorem CutData.map (k : CutData Γ A B t s) (i : Force.extend f Γ Δ) :
    CutData Δ (f A) (f B) (f t) (f s) := by
  have a := carry i k.reg
  have b := carry i k.big
  rw [renReg] at a b
  exact ⟨k.ground.map i,a,b,carry i k.lt,carryCarrier i k.left,carryCarrier i k.right⟩

theorem CutData.point (k : CutData Γ A B t s)
    (v : Pf Γ (.mem p B) 0) (h : Pf Γ (cutF p t a) 0) :
    Pf Γ (.mem a A) (2^100+2311) := by
  let q := HF.Formula.mem t s
  have r := ap (readCarrier k.right p).1 v
  have z := diagonalCut (k.ground.push q) (extra q k.reg) (extra q k.big)
    (get List.mem_cons_self) (extra q r) (extra q h)
  exact ap (readCarrier k.left a).2 (z.inlineProof k.lt)

theorem validDepth : depth Saved.validF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem CutData.valid (k : CutData Γ (σ 2) (σ 3) (σ 9) s) :
    Pf Γ (rename σ Saved.validF) (2^100+2323) := by
  suffices g : Goal Γ (rename σ Saved.validF) (2^100+2323) from
    g ((depth_rename ..).le.trans validDepth)
  simp only [Saved.validF,rename,renCut]
  apply closeCut (d:=2^100+2311) (σ 3) (σ 9) (σ 2)
  intro m Δ f i p a vp cut
  exact (k.map i).point vp cut

theorem CutData.source (k : CutData Γ (σ 0) (σ 1) (σ 8) s) :
    Pf Γ (rename σ Saved.sourceF) (2^100+2323) := by
  suffices g : Goal Γ (rename σ Saved.sourceF) (2^100+2323) from
    g ((depth_rename ..).le.trans sourceDepth)
  simp only [Saved.sourceF,rename,renCut]
  apply closeCut (d:=2^100+2311) (σ 1) (σ 8) (σ 0)
  intro m Δ f i p a vp cut
  exact (k.map i).point vp cut

/-- Restriction from a to u, from v to λ, and from b to v uses
only the retained graph and the five carrier definitions. -/
theorem threeCuts {j : Fin 19 → Fin n} (k : Ground Γ)
    (h : Pf Γ (rename (Five.graphMap j) anchor) 0) (p : Five.All Γ j) :
    CutData Γ (j 8) (j 4) (j 12) (j 14) ∧
    CutData Γ (j 6) (j 2) (j 13) (j 15) ∧
    CutData Γ (j 2) (j 0) (j 15) (j 16) := by
  let a := Five.graphMap j
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₂ := Pin.reg (Given.left (Given.split k₂)) (by decide)
  have r₃ := Pin.reg (Given.left (Given.split k₃)) (by decide)
  have r₄ := Pin.reg (Given.left (Given.split k₄)) (by decide)
  have r₅ := Pin.reg (Given.left (Given.split k₅)) (by decide)
  have r₆ := Pin.reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have x : Pf Γ (.mem (a 2) (a 3)) 512 :=
    pad (Given.pf (Given.left (Given.split c₂))) (by decide)
  have y : Pf Γ (.mem (a 3) (a 4)) 512 :=
    pad (Given.pf (Given.left (Given.split c₃))) (by decide)
  have z : Pf Γ (.mem (a 4) (a 5)) 512 :=
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)
  have w : Pf Γ (.mem (a 5) (a 6)) 566 :=
    pad (Given.pf (Given.right (Given.split c₄))) (by decide)
  have xa := Order.Compose.trans (ordinal r₄) y x
  have lv := Order.Compose.trans (ordinal r₅) z y
  exact ⟨⟨k,r₂,r₄,xa,p.u.carrier,p.a.carrier⟩,
    ⟨k,r₃,r₅,lv,p.middle.carrier,p.v.carrier⟩,
    ⟨k,r₅,r₆,w,p.v.carrier,p.b.carrier⟩⟩

/-- Four of the sixteen universal conjuncts need no new set construction.
All four proofs are available independently of the first four slots. -/
theorem fourLaws {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (Five.context (setupTheory Ω)) Γ) :
    Pf Γ (rename Five.middleSlots Saved.sourceF) (2^100+2323) ∧
    Pf Γ (rename Five.middleSlots Saved.validF) (2^100+2323) ∧
    Pf Γ (rename Five.lastSlots Saved.sourceF) (2^100+2323) ∧
    Pf Γ (rename Five.lastSlots Saved.validF) (2^100+2323) := by
  obtain ⟨a,b,c⟩ := threeCuts ((Five.groundAt Ω).map i) (Five.graphFacts i).1 (Five.tables i)
  exact ⟨pad (middleSource i) (by decide), b.valid (σ:=Five.middleSlots),
    a.source (σ:=Five.lastSlots), c.valid (σ:=Five.lastSlots)⟩

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
