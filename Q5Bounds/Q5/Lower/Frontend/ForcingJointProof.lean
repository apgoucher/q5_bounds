import Q5Bounds.Q5.Lower.Frontend.ForcingJointLift
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinJoint

/-! # Joint refinement at two stages of a single history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Measure.Pinned (joint jointOfSteps)

/-- x is the upper condition, c its cut at a and y the earlier refinement.
The union z is only required to satisfy the ordinary row-set and support laws. -/
structure Merge (Γ : List (HF.Formula n)) (g a b x y c z : Fin n) : Prop where
  ground : Ground Γ
  hist : Pf Γ (history g b) 0
  high : Pf Γ (stepF g b x x) 0
  low : Pf Γ (stepF g a y c) 0
  restrict : Hit Γ (cutF x a c) 24
  limits : Bounds Γ x y a
  left : Pf Γ (sub x z) 256
  right : Pf Γ (sub y z) 256
  split : Pf Γ (cover x y z) 256
  rawZ : Pf Γ (raw z) (2^180)
  rankZ : Pf Γ (inLevelF z b) (2^180)
  rankY : Pf Γ (inLevelF y b) H

theorem Merge.map (h : Merge Γ g a b x y c z) (j : Force.extend f Γ Δ) :
    Merge Δ (f g) (f a) (f b) (f x) (f y) (f c) (f z) := by
  have m := Force.carry j h.hist
  have k := Force.carry j h.rawZ
  have l := Force.carry j h.rankZ
  have u := Force.carry j h.rankY
  rw [renameHistory] at m
  rw [renRaw] at k
  rw [renIn] at l u
  exact ⟨h.ground.map j,m,stepCarry j h.high,stepCarry j h.low,h.restrict.shiftCut j,
    h.limits.map j,Force.carry j h.left,Force.carry j h.right,Force.carry j h.split,k,l,u⟩

private theorem lowerCase (h : Merge Γ g a b x y c z)
    (lt : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g z t r) 0) (l : Pf Γ (.mem t a) 0) :
    Pf Γ (consistentF g z z t r) (2^170) := by
  have u := trigger h.ground h.hist (unpack h.high).left.pf lt v
    (unpack h.low).right.right.left h.right act
  have k := pad (e:=2^145) (evalAt h.low l v u) (by decide)
  have j : Sends Γ g t r z y (H+136) :=
    Sends.union h.split (h.limits.back h.restrict l k) (Sends.self y)
  exact pad (j.unique k) (by decide)

private theorem upperCase (h : Merge Γ g a b x y c z)
    (lt : Pf Γ (.mem t b) 0) (v : Pf Γ (coordinateF t) 0)
    (act : Pf Γ (test g z t r) 0) (l : Pf Γ (Force.N (.mem t a)) 0) :
    Pf Γ (consistentF g z z t r) (2^170) := by
  have u := trigger h.ground h.hist (unpack h.high).left.pf lt v
    (unpack h.high).right.right.left h.left act
  have k := evalAt h.high lt v u
  have j : Sends Γ g t r z x (H+136) :=
    Sends.union h.split (Sends.self x) (h.limits.absent v l g r)
  exact pad (j.unique k) (by decide)

theorem Merge.consistency (h : Merge Γ g a b x y c z) (lt : Pf Γ (.mem t b) 0)
    (v : Pf Γ (coordinateF t) 0) (act : Pf Γ (test g z t r) 0) :
    Pf Γ (consistentF g z z t r) (2^170+20) := by
  let P := HF.Formula.mem t a
  let Q := Force.N P
  have l : Merge (P :: Γ) g a b x y c z := h.map (push Γ P)
  have u : Merge (Q :: Γ) g a b x y c z := h.map (push Γ Q)
  have i := lowerCase l (extra P lt) (extra P v) (extra P act) (get List.mem_cons_self)
  have j := upperCase u (extra Q lt) (extra Q v) (extra Q act) (get List.mem_cons_self)
  exact pad (byStage (small (dep_con ..)) i j) (by decide)

theorem Merge.below (h : Merge Γ g a b x y c z) (inc : Pf Γ (sub w z) 256)
    (lev : Pf Γ (inLevelF w b) H) : Pf Γ (stepF g b z w) (2^200) := by
  apply pad (d:=2^180+86) _ (by decide)
  refine build (d:=2^180) h.rankZ (pad lev (by decide)) h.rawZ ?_
  intro m Δ f j t r i coord act
  have k := (h.map j).consistency i coord act
  exact pad (shrinkCons (z:=f w) (Force.carry j inc) k) (by decide)

/-- The same z witnesses both links in the final order. -/
theorem Merge.refine (h : Merge Γ g a b x y c z) (F : Force.Site n)
    (frame : Frame Γ b F.carrier F.order) (pair : pairLaw n ∈ Γ) :
    Pf Γ (joint F x y) (2^200+600) :=
  jointOfSteps F frame pair h.hist
    (h.below h.left (pad (unpack h.high).left.pf (by decide)))
    (h.below h.right h.rankY) (h.limits.liftStep h.low h.rankY) h.high

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
