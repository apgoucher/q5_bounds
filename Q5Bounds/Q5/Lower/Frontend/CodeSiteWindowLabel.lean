import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageFirst
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRegistered

/-! # The selector labels and their two level bounds

A label belongs to the family level and is a name in the final order.
The family level sits below both the listed universe and the stage of
the selector. Assignment agreement uses the same stage and coordinate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt carryActive)
open Foundation (carryMem)
open Power.Recode
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X q t : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

private theorem partsOfLabel (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 512) :
    Pf Γ (.mem y K) 537 ∧ Pf Γ (Force.named (targetSite α) y) 537 := by
  have j := (((Hit.mk a.labels (of_decide_eq_true rfl)).atSlot y).left.ap ys)
  exact ⟨j.left.pf,j.right.pf⟩

theorem Window.ofLabel (a : Window Γ α B δ K σ c J S)
    (un : Universe Γ α U W M) (ys : Pf Γ (.mem y S) 512) :
    Inside Γ (targetSite α) (α 12) y (2^243) := by
  obtain ⟨l,v⟩ := partsOfLabel a ys
  have j := Joint.Head.levelIn un.data.low a.family.small a.family.low
  exact ⟨pad (Greatest.Permutation.Diagonal.down un.data.low j l) (by decide),
    pad v (by decide)⟩

theorem Window.agreement (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M) :
    Common.Agreement Γ (targetSite α) σ := by
  obtain ⟨region,law⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  exact region.agreement law a.upper a.coord

theorem Window.labelLow (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 512) : Pf Γ (.mem y J) (2^121) := by
  let L := HF.Formula.mem δ c
  have i := Force.addContext Γ L
  have lt := Order.Compose.trans (Order.Compose.ordOfReg a.stage.low.reg) a.upper a.lower
  have j := Joint.Head.levelIn (a.stage.low.map i) (c:=δ)
    (get List.mem_cons_self) (a.family.low.map i)
  have l := Greatest.Permutation.Diagonal.down (a.stage.low.map i) j
    (Order.extra L (partsOfLabel a ys).1)
  exact pad (l.inlineProof lt) (by decide)

theorem Window.putLabel (a : Window Γ α B δ K σ c J S)
    (l : Pf Γ (.mem y K) d) (v : Pf Γ (Force.named (targetSite α) y) d) :
    Pf Γ (.mem y S) (d+52) := by
  have j := ((Hit.mk a.labels (of_decide_eq_true rfl)).atSlot y).right
  exact pad (ap j.pf (l.andI v (of_decide_eq_true rfl))) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
