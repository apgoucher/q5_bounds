import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport

/-! # Supporting two full-height conditions on a common union. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint)
variable {p : Fin n} {α : Fin 19 → Fin n}

open private allRows from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport

private theorem bothInside (k : Ground Γ) (reg : Pf Γ (regularF b) 24)
    (ix : Pf Γ (inLevelF x b) 24)
    (iy : Pf Γ (inLevelF y b) 24) (cv : Pf Γ (cover x y z) 256)
    (rawZ : Pf Γ (raw z) (2^110+224)) : Pf Γ (inLevelF z b) (2^110+579) := by
  have o := ordOfReg reg
  have lev := Decide.NameChild.existsLevel ix
  have hy := pad iy (show 24 ≤ 2^100+1024 by decide)
  have ranks₀ := (Hit.mk rawZ (small (depthRaw z))).ranksAt reg
  let P := andF (.mem 0 b.succ) (rank z.succ b.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := allRows (u:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i hy) (carry i cv) ranks₀.opened.right
  have l := lowerOfBound ranks₀.opened.left.pf u
  have low : Pf Γ (lowerBound z b) (2^110+323) := by
    refine ranks₀.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact fromLower k o lev low

theorem fullSupport (k : Inputs Γ) (reg : Pf Γ (regularF b) 24)
    (hi : Pf Γ (stepF g b x x) 0)
    (lo : Pf Γ (stepF g b y c) 0) (both : Pf Γ (doubleton x y p) 0)
    (un : Pf Γ (join p z) 0) : Support Γ b x y z := by
  have E := k.ground.equality
  have cv := pad (coverJoin E both un) (show 175 ≤ 256 by decide)
  have h := unpack hi
  have l := unpack lo
  have uz := rawJoin k cv h.right.right.left l.right.right.left
  have j := bothInside k.ground reg h.left.pf l.left.pf cv uz
  exact ⟨pad (subJoin (E.leftMem (pad both (by decide))) un) (by decide),
    pad (subJoin (E.rightMem (pad both (by decide))) un) (by decide),cv,
    pad uz (by decide),pad j (by decide)⟩

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
