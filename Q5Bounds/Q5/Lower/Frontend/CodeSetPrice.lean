import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise

/-! # Depth bounds for lifting the set-theoretic progress proof -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)

namespace SetProof
variable {n d r B : Nat}

/-- Each charged conclusion pays at least four times its depth.
Uncharged steps preserve depth or select a subformula. -/
theorem Deriv.depth_rank {Δ : List (HF.Formula n)} {p : HF.Formula n}
    (a : Deriv Δ p r d) (hyps : ∀ u ∈ Δ, depth u ≤ B) (room : r ≤ 4*B) : depth p ≤ B := by
  induction a with
  | hyp i => exact hyps _ i
  | impI _ _ | classical _ _ | allI _ _ =>
    unfold price at room
    omega
  | mp _ _ ih _ =>
    have h := ih hyps (le_trans (le_max_left ..) room)
    rw [depth] at h
    omega
  | allE _ _ _ =>
    rw [depth_rename]
    rw [price,depth] at room
    omega
  | subst _ σ ih =>
    rw [depth_rename]
    apply ih _ room
    intro u hu
    have h := hyps _ (List.mem_map_of_mem (f := rename σ) hu)
    rw [depth_rename] at h
    exact h
  | weaken _ incl ih => exact ih (fun u hu => hyps u (incl u hu)) room
  | enlarge _ rank _ ih => exact ih hyps (rank.trans room)

end SetProof

namespace CodeInduction.Line
namespace ScreenDepth
open MatrixEval RejectPath
open private plainCost instCost unaryCost numCost coreCost matchCost
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

/-- Keep just one extra bit above the largest component of the rejection test. -/
private theorem total236 : cost MatrixEval.reject ≤ 2^236 := by
  rw [MatrixEval.reject, cost, MatrixEval.RejectRoot.Numeric.combined, cost, Unary.full, cost,
    Unary.combined, cost, Inst.combined, cost]
  have a := plainCost
  have b := instCost
  have c := unaryCost
  have d := numCost
  have e := coreCost
  have f := matchCost
  omega

end ScreenDepth

private theorem acceptableCore245 (p : MatrixEval.P)
    (a : depth (searchF p) ≤ 1020 + 400 * 2^236) :
    depth (VonNeumannArithmetic.andF (VonNeumannArithmetic.number 0) (.imp (searchF p) .bot)) ≤ 2^245 := by
  have b : depth (VonNeumannArithmetic.number (0 : Fin 1)) ≤ 1000 := by decide +kernel
  rw [depth_and, depth, depth]
  omega

theorem acceptable_depth245 : depth acceptable ≤ 2^245 :=
  acceptableCore245 _ ((ScreenDepth.search_depth _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 400 ScreenDepth.total236) 1020))

theorem acceptable_depth248 : depth acceptable ≤ 2^248 :=
  acceptable_depth245.trans (by decide)

namespace Ground

theorem depth_progress {B : HF.Formula 1} {b : Nat} (h : depth B ≤ b) :
    depth (progressiveF (invariantF B)) ≤ b + 976 := by
  have hl := depth_line h
  simp only [progressiveF,beforeF,invariantF,depth,depth_rename]
  omega

theorem progressive_depth246 : depth (progressiveF (invariantF acceptable)) ≤ 2^246 :=
  (depth_progress acceptable_depth245).trans (by decide)

theorem progressive_depth249 : depth (progressiveF (invariantF acceptable)) ≤ 2^249 :=
  progressive_depth246.trans (by decide)

end Ground
end CodeInduction.Line
end Q5Bounds.Frontend
