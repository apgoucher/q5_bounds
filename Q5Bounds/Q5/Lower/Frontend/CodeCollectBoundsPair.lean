import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionBase
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # Coding a bounded graph inside a regular level

For x in V_s and i below θ, choose a single t strictly between both
s,i and θ. Thus x and i already belong to V_t. One more intermediate
level gives the two rank increases for their ordered pair. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (added EqEnv)
open Order.Compose (Goal Hit done ordOfReg memOfIn)
open Order.Compose.Joint.Ordinals (Rise chooseBound)
open GraphKit.Orders (inLevelF)
open Decide.CheckRank (Frame)
open Q5Bounds.Theory (ordinalFormula)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)}
  {θ V x s i w t j : Fin n}

private theorem belowNext (E : EqEnv Γ) (h : Rise Γ s j)
    (o : Pf Γ (ordinalFormula t) 152) (l : Pf Γ (.mem j t) 24) :
    Pf Γ (.mem s t) 182 := by
  cases h with
  | same => exact pad l (by decide)
  | strict a => exact Order.Compose.trans o l a
  | equal a => exact pad (ap (E.mem (E.symm a) (E.refl t)) l) (by decide)

def above (s i θ : Fin n) :=
  ex (andF (.mem 0 θ.succ) (andF (.mem s.succ 0) (.mem i.succ 0)))

theorem common (laws : Order.Compose.Joint.Ordinals.Inputs Γ) (top : Frame Γ θ V)
    (lt : Pf Γ (.mem s θ) 24) (r : Pf Γ (.mem i θ) 24) :
    Pf Γ (above s i θ) (2^110+74) := by
  refine chooseBound laws (ordOfReg top.reg) lt r (of_decide_eq_true rfl) ?_
  intro Ξ grow j left right jθ _
  have ext : Force.extend id Γ Ξ := fun p h => by rw [renameId]; exact grow p h
  let P := andF (.mem j.succ 0) (.mem 0 θ.succ)
  have f := added P Ξ
  have a := (top.map ext).limit jθ
  have b := (top.map (Force.comp ext f)).below a.opened.right.pf
  have o := Order.Compose.ordinalDown (ordOfReg (top.map (Force.comp ext f)).reg)
    a.opened.right.pf
  have u := belowNext b.ground.equality (left.map f) o a.opened.left.pf
  have v := belowNext b.ground.equality (right.map f) o a.opened.left.pf
  refine pad (a.elim (p:=above s i θ) (e:=242) ?_ (of_decide_eq_true rfl)) (by decide)
  refine Goal.witness 0 ?_
  exact (done a.opened.right.pf).leftRight ((done u).leftRight (done v))

private theorem promoted (top : Frame Γ θ V) (tθ : Pf Γ (.mem t θ) 24)
    (st : Pf Γ (.mem s t) 48) (it : Pf Γ (.mem i t) 48)
    (l : Pf Γ (inLevelF x s) (2^200)) (o : Pf Γ (ordered x i w) 0) :
    Pf Γ (.mem w V) (2^210) := by
  let P := andF (.mem t.succ 0) (.mem 0 θ.succ)
  have f := added P Γ
  have j := top.limit tθ
  have low := top.below tθ
  have mid := (top.map f).below j.opened.right.pf
  have a := Order.Compose.mono low.ground low.ordinal low.existsLevel st l
  have b := low.contains it
  have k : Hit Γ (ordered x i w) 48 := ⟨pad o (by decide),of_decide_eq_true rfl⟩
  have rank := Order.Compose.Rank.pairRank (low.map f) mid (top.map f).layer
    j.opened.left.pf j.opened.right.pf (k.map f)
    (Order.Compose.Rank.carryIn f a) (pad (Order.Compose.Rank.carryIn f b) (by decide))
  have result := memOfIn (top.map f).layer.unif (top.map f).lev rank
  refine pad (j.elim (p:=HF.Formula.mem w V) (e:=2^209) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (done result).raise (by decide)

theorem pairRoom (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (top : Decide.CheckRank.Frame Γ θ V) (lt : Pf Γ (.mem s θ) 24)
    (l : Pf Γ (inLevelF x s) (2^200)) (r : Pf Γ (.mem i θ) 24)
    (o : Pf Γ (ordered x i w) 0) : Pf Γ (.mem w V) (2^220) := by
  let P := andF (.mem 0 θ.succ) (andF (.mem s.succ 0) (.mem i.succ 0))
  let f := added P Γ
  have a : Hit Γ (ex P) (2^110+74) := ⟨common laws top lt r,of_decide_eq_true rfl⟩
  have y := a.opened
  have u := promoted (x:=x.succ) (w:=w.succ) (top.map f) y.left.pf
    y.right.left.pf y.right.right.pf (Order.Compose.Rank.carryIn f l) (carry f o)
  exact pad (a.elim (p:=HF.Formula.mem w V) (e:=2^210)
    (done u) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.CollectBounds
end
