import Q5Bounds.Q5.Lower.Frontend.CodeComposeFire
import Q5Bounds.Q5.Lower.Frontend.CodeRowRank

/-! # Fixed-history composition from the four ground inputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

private theorem evaluate (k : Pf Γ (stepF g s x y) 0)
    (i : Pf Γ (.mem c s) 78) (v : Pf Γ (coordinateF c) 0)
    (b : Pf Γ (test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x y c r) (2^100+1472) := by
  have a := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by decide)

/-- A valid step restricts to arbitrary cuts on both sides.
Only the step on the right needs to be assumed reflexive. -/
theorem lower (k : Ground Γ) (reg : Pf Γ (regularF s) 0)
    (xy : Pf Γ (stepF g s x y) 0) (yy : Pf Γ (stepF g s y y) 0)
    (i : Pf Γ (.mem t s) 0) (coord : Pf Γ (coordinateF t) 0)
    (l : Pf Γ (cutF x t a) 24) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (stepF g t a b) (2^180) := by
  have h : Scope Γ t := ⟨k,coord,levelExists (unpack xy).left.pf i⟩
  have u : Slice Γ x t a := ⟨h,(unpack xy).right.right.left,⟨l,small (dep_cut ..)⟩⟩
  have v : Slice Γ y t b :=
    ⟨h,(unpack yy).right.right.left,⟨pad r (by decide),small (dep_cut ..)⟩⟩
  apply pad (d:=2^148+643) _ (by decide)
  refine build (d:=2^148+557) (pad u.inside (by decide)) (pad v.inside (by decide))
    (pad (rawCut u.cut u.raw) (by decide)) ?_
  intro m Δ σ ext c j mem cc test
  have small : Smaller Δ (σ x) (σ t) (σ a) c := ⟨u.map ext,mem⟩
  have ord := Force.carry ext (ordOfReg (pad reg (by decide)))
  rw [renOrd] at ord
  have old := trans ord (t:=σ t) (Force.carry ext i) mem
  have f := evaluate (stepCarry ext xy) old cc (small.trigger test)
  refine small.consistency (v.cut.shiftCut ext) ?_ f
  intro n Γ t c w j y a ground ct lev earlier row index left right
  exact rowRank ground ct lev earlier row index left right

/-- No level or step law is taken as a ground axiom. The two ordinary
induction instances are applied to the predicates Q and C. -/
theorem derive (h : Inputs Ω) : StepComposition Ω :=
  deriveLower h (fun ground reg xy yy i coord left right =>
    lower ground reg xy yy i coord left right)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
