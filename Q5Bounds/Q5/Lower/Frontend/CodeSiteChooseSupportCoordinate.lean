import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportTyped
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHead

/-! # Bounding a new row's coordinate

A low mixed row forces its coordinate below the regular stage.
At that coordinate the original row fits too, so the common support
bound on the images applies to the original row.
-/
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

open private coordinateLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHead
open private Joint.lowBound from Q5Bounds.Q5.Lower.Frontend.ForcingJointBounds
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open PinBuild

private theorem belowAtRow (k : Joint.Ordinals.Inputs Γ)
    (ord : Pf Γ (ordinalFormula θ) 160) (co : Pf Γ (coordinateF τ) 0)
    (low : Pf Γ (inLevelF w θ) 0) (r : Pf Γ (rowF w τ i x b) 144) :
    Pf Γ (.mem τ θ) (2^156) := by
  let P := ordinalFormula θ
  let A := rowF w τ i x b
  have lo := coordinateLow (τ:=τ) (η:=θ) (w:=w) (i:=i) (x:=x) (b:=b)
    ((k.ground.push P).push A) (get (.tail _ List.mem_cons_self))
    (pad (extra A (extra P low)) (by decide)) (get List.mem_cons_self)
  have u := (lo.inlineProof (extra P r)).inlineProof ord
  have t := ordOfReg (regularAt co)
  exact pad (k.reverse (pad ord (by decide)) (f:=id)
    (fun _ h => by rw [renameId]; exact h) τ t (pad u (by decide))) (by decide)

private theorem belowSource (k : Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (low : Pf Γ (inLevelF w θ) 0)
    (co : Pf Γ (coordinateF τ) 0) (lt : Pf Γ (.mem τ θ) 0)
    (ord : Pf Γ (ordinalFormula β) 160) (src : Pf Γ (hasF y τ i x a) 144)
    (live : Hit Γ (raw y) 72) (bd : Hit Γ (rank y θ β) 0) :
    Pf Γ (.mem τ β) (2^157) := by
  let P := andF (.mem 0 y.succ) (rowF 0 τ.succ i.succ x.succ a.succ)
  let u := added P Γ
  have v : Hit Γ (ex P) 144 := ⟨src,of_decide_eq_true rfl⟩
  have r := carry u reg
  have t := carry u co
  have o := carry u ord
  have b := bd.map u
  rw [renReg] at r
  rw [renCoord] at t
  rw [renOrd] at o
  rw [renRank] at b
  have yes := Joint.lowBound (w:=0) (t:=τ.succ) (i:=i.succ) (u:=x.succ) (b:=a.succ)
    (k.ground.map u) r ((Decide.NameChild.existsLevel low).shiftExists u)
    (live.shiftRaw u) (carry u lt) v.opened.left.pf v.opened.right.pf
  have j := b.atSlot 0
  simp only [rename,renIn] at j
  have earlier := ((j.ap v.opened.left.pf).ap yes).pf
  let A := inLevelF (0 : Fin (n+1)) β.succ
  let z := Joint.push (P :: Γ.map (rename Fin.succ)) A
  have use := belowAtRow (w:=0) (i:=i.succ) (x:=x.succ) (b:=a.succ)
    (θ:=β.succ) (τ:=τ.succ) (k.map (Force.comp u z))
    (extra A o) (extra A t) (get List.mem_cons_self) (pad (extra A v.opened.right.pf) (by decide))
  exact pad (v.elim (p:=.mem τ β) (done (use.inlineProof earlier))
    (of_decide_eq_true rfl)) (by decide)

private theorem atSourceBound (c : Covers Γ false B D η e θ β)
    (z : Guard Γ B D η e w p y τ i x a b 144)
    (reg : Pf Γ (regularF θ) 24) (lt : Pf Γ (.mem τ θ) 0) :
    Pf Γ (rank y θ β) (2^234+180) := by
  let R := HF.Formula.mem η θ
  have v := c (Joint.push Γ R) p y (get List.mem_cons_self)
    (extra R z.selector) (extra R z.image) (extra R z.linked)
  exact pad (v.pf.inlineProof (Order.Compose.trans (ordOfReg reg) lt z.later)) (by decide)

theorem belowMixed (h : SupportData Γ B D s η δ) (c : Covers Γ false B D η e θ β)
    (z : Guard Γ B D η e w p y τ i x a b 144) (reg : Pf Γ (regularF θ) 24)
    (low : Pf Γ (inLevelF w θ) 0) (ord : Pf Γ (ordinalFormula β) 160) :
    Pf Γ (.mem τ β) (2^235) := by
  let C := coordinateF τ
  let I := HF.Formula.mem τ θ
  let R := rank y θ β
  let Y := raw y
  let Y' := HF.Formula.mem y D
  let k := h.laws
  have u := Joint.push Γ C
  have co : Pf (C :: Γ) C 0 := get List.mem_cons_self
  have lt := belowAtRow (k.map u) (pad (extra C (ordOfReg reg)) (by decide)) co
    (extra C low) (extra C z.target)
  let j := Joint.push (C :: Γ) I
  let f := Force.comp u j
  have rankAt := atSourceBound (c.map f) (z.map f) (extra I (extra C reg)) (get List.mem_cons_self)
  have r := (rawOfMember (p:=y) (extra Y' h.target) (get List.mem_cons_self)).pf.inlineProof z.image
  let a₀ := Force.comp f (Joint.push _ R)
  let a₁ := Force.comp a₀ (Joint.push _ Y)
  have q := belowSource (τ:=τ) (θ:=θ) (β:=β) (w:=w) (y:=y) (i:=i) (x:=x) (a:=a) (k.map a₁) (reg:=extra Y (extra R (extra I (extra C reg))))
    (extra Y (extra R (extra I (extra C low)))) (extra Y (extra R (extra I co)))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (extra Y (extra R (extra I (extra C ord))))
    (extra Y (extra R (extra I (extra C z.source))))
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw ..)⟩
    ⟨get (.tail _ List.mem_cons_self),Order.Compose.small (supportSize false y θ β)⟩
  have out := (q.inlineProof (extra R (extra I (extra C r)))).inlineProof rankAt
  exact pad ((out.inlineProof lt).inlineProof (originalType h z).left.pf) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
