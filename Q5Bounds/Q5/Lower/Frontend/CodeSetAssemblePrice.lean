import Q5Bounds.Q5.Lower.Frontend.CodeSetFinish

/-! # Depth and price of the open verifier tests

Only the three forcing tests depend on the search depth. We bound
each field before forming the conjunction and closing the eleven slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Line.Ground (inductionF invariantF lineF premise response readout)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Link.transDepth from Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs

namespace Assembly

private theorem testBound {n : Nat} {P : HF.Formula n} (f : Fin (n+4) → Fin 12)
    (h : depth P ≤ 2^250+977) :
    depth (rename f (Restricted.test atomic P)) ≤ 2^253 := by
  rw [depth_rename]
  have a : depth (Restricted.test atomic P) ≤ 86 + 4 * depth P :=
    Line.Ground.depth_bound _ _ _ _ _ _
  exact (a.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 86)).trans (by decide)

private theorem inductionDepthOf {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    depth (inductionF (invariantF B)) ≤ 2^250+977 := by
  rw [Line.Ground.depth_induction,invariantF,depth,depth]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Line.Ground.depth_line h) 1) 1) 5

private theorem inductionDepth :
    depth (inductionF (invariantF Line.acceptable)) ≤ 2^250+977 :=
  inductionDepthOf Line.acceptable_depth

private theorem premiseDepth {B : HF.Formula 1} (h : depth B ≤ 2^250) :
    depth (premise B) ≤ 2^250+977 := by
  have a := Line.Ground.depth_line h
  rw [lineF,depth_rename,depth] at a
  omega

private theorem readoutDepth : depth readout ≤ 2^250+977 := by
  have a : depth Line.satF ≤ 800 := Line.satDepth
  rw [readout,depth,response,Line.Ground.positive,depth_rename,depth_rename]
  have upper (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+977 :=
    (Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1).trans (by decide)
  exact upper _ _ a Line.check_depth

private theorem pair {P Q : HF.Formula 12} {a b : Nat} (h : depth P ≤ a) (g : depth Q ≤ b) :
    depth (andF P Q) ≤ max a b + 3 := by
  rw [depth_and]
  omega

private theorem assembled {a b i j s ind out refl trans data check : HF.Formula 12}
    (ha : depth a ≤ 2^253) (hb : depth b ≤ 2^253)
    (hi : depth i ≤ 2^253) (hj : depth j ≤ 2^253) (hs : depth s ≤ 2^253)
    (hind : depth ind ≤ 2^253) (hout : depth out ≤ 2^253)
    (hr : depth refl ≤ 2^253) (ht : depth trans ≤ 2^253)
    (hd : depth data ≤ 2^253) (hc : depth check ≤ 2^253) :
    depth (Link.combine andF a b i j s ind out refl trans data check) ≤ 2^253+30 := by
  have laws := pair hind (pair hout (pair hr (pair ht hd)))
  exact (pair ha (pair hb (pair hi (pair hj (pair hs (pair laws hc)))))).trans (by decide)

theorem testsDepth : depth Link.testsF ≤ 2^253+30 := by
  unfold Link.testsF
  apply assembled
  · decide
  · rw [depth_rename]; decide +kernel
  · decide
  · decide
  · decide
  · exact testBound _ inductionDepth
  · exact testBound _ readoutDepth
  · rw [depth_rename]; decide +kernel
  · rw [depth_rename]; exact Link.transDepth.trans (by decide)
  · exact Link.data_depth.trans (by decide)
  · exact testBound _ (premiseDepth Line.acceptable_depth)

private theorem close (P : HF.Formula 12) (h : depth P ≤ 2^253+30) :
    depth (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex P))))))))))) ≤ 2^253+63 := by
  simp only [depth_ex]
  omega

theorem requestDepth : depth Link.requestF ≤ 2^253+63 := close _ testsDepth

private theorem constructionDepth {P Q : HF.Formula 1}
    (a : depth P ≤ 2^250) (b : depth Q ≤ 2^253+63) :
    depth (.imp P Q) ≤ 2^253+64 := by
  rw [depth]
  omega

theorem cap {n : Nat} {P : HF.Formula n} {k : Nat} (d : depth P ≤ k)
    (h : 24 + 4 * k + 128 ≤ 2^256) : price P + 128 ≤ 2^256 :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 d) 24) 128).trans h

end Assembly

theorem testsPrice : price Link.testsF + 128 ≤ 2^256 :=
  Assembly.cap Assembly.testsDepth (by decide)

theorem requestPrice : price Link.requestF + 128 ≤ 2^256 :=
  Assembly.cap Assembly.requestDepth (by decide)

theorem constructionPrice : price Link.construction + 128 ≤ 2^256 :=
  Assembly.cap (Assembly.constructionDepth Line.acceptable_depth Assembly.requestDepth) (by decide)

end Q5Bounds.Frontend.SetProof
end
