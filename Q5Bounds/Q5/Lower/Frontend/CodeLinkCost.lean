import Q5Bounds.Q5.Lower.Frontend.CodeForceApply
import Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder

/-! # Rank allowance for the linked forcing packet

The three fixed tests share the depth estimates for the numerical
search and the simultaneous line implication. The varying links enter
the packet only through conjunction.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (depth depth_rename)
open Line.Ground (atNames readout lineF inductionF invariantF allCost)
open private condRank from Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish
open private pairCap from Q5Bounds.Q5.Lower.Frontend.CodeForceApply

theorem checkRank255 : formulaRank (check Line.acceptable) ≤ 2^255 :=
  (Line.Ground.ranks8 Line.acceptable_depth η).1.trans
    (by decide : Line.Ground.rowCost (2^250) ≤ 2^255)

private theorem priceAt {φ : HF.Formula 8} (h : depth φ ≤ 2^250+1) :
    formulaRank (atNames φ η) + 2 ≤ 2^255 := by
  apply le_trans (Nat.add_le_add_right (Line.Ground.forceRank φ η) 2)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) _) _)
  decide

private theorem readoutBound : formulaRank (atNames readout η) + 2 ≤ 2^255 := by
  apply priceAt
  have a : depth Line.satF ≤ 800 := by decide +kernel
  rw [readout,depth,Line.Ground.response,Line.Ground.positive,depth_rename,depth_rename]
  have cap (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+1 :=
    Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1
  exact cap _ _ a Line.check_depth

theorem readoutRank255 : formulaRank (atNames readout η) ≤ 2^255 :=
  (Nat.le_add_right _ 2).trans readoutBound

private theorem inductionBound {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    allCost B + 1 ≤ 2^255 :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Line.Ground.depth_line h) 7)) 363) 1).trans
    (by decide : 363 + 16 * (2^250 + 970 + 7) + 1 ≤ 2^255)

private theorem inductionPrice (B : HF.Formula 1) :
    formulaRank (atNames (inductionF (invariantF B)) fixed) ≤ allCost B + 1 := by
  have h := Line.Ground.forceRank (inductionF (invariantF B)) fixed
  rw [Line.Ground.depth_induction,invariantF,depth,depth] at h
  apply h.trans
  unfold allCost
  omega

theorem inductionRank255 :
    formulaRank (atNames (inductionF (invariantF Line.acceptable)) fixed) ≤ 2^255 :=
  (inductionPrice _).trans (inductionBound Line.acceptable_depth)

theorem lawsRank255 {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (laws (attached links)) + 2 ≤ 2^255 :=
  certificate_rank (by decide) (inductionBound Line.acceptable_depth) (pairCap readoutBound rank)

private theorem combinePacket {B : HF.Formula 1} {p : Form Env}
    (hc : formulaRank (check B) ≤ 2^255) (hp : formulaRank p + 2 ≤ 2^255) :
    formulaRank (packet B p) ≤ 2^255 := by
  have hl : formulaRank p ≤ 2^255 := (Nat.le_add_right _ 2).trans hp
  have small : formulaRank condition ≤ 2^255 := condRank.trans (by decide)
  exact max_le small (max_le hl hc)

theorem packetRank255 {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (packet Line.acceptable (laws (attached links))) ≤ 2^255 :=
  combinePacket checkRank255 (lawsRank255 rank)

private theorem reserve {n : Nat} (h : n ≤ 2^255) : n + 20 ≤ 2^256 :=
  (Nat.add_le_add_right h 20).trans (by decide)

theorem checkRoom : formulaRank (check Line.acceptable) + 20 ≤ 2^256 :=
  reserve checkRank255

theorem readoutRoom : formulaRank (atNames readout η) + 20 ≤ 2^256 :=
  reserve readoutRank255

theorem inductionRoom :
    formulaRank (atNames (inductionF (invariantF Line.acceptable)) fixed) + 20 ≤ 2^256 :=
  reserve inductionRank255

theorem packetRoom {links : Form Env} (rank : formulaRank links + 2 ≤ 2^255) :
    formulaRank (packet Line.acceptable (laws (attached links))) + 20 ≤ 2^256 :=
  reserve (packetRank255 rank)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
