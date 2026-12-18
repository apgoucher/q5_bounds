import Q5Bounds.Q5.Lower.GraphOrdersRegular

/-! # Size of the fixed stage-order tests -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

private theorem cons {t : Test} {ts : List Test} {n : Nat}
    (h : t.size ≤ n) (k : size ts ≤ n) : size (t::ts) ≤ n + 6 :=
  Nat.add_le_add_right (max_le h k) _

private theorem regular_cost : size regularTests ≤ 2000 := by
  have a := failureTest_bound (.imp badF .bot)
  have b := ambientTest_bound badF
  have c := ambientTest_bound valueF
  have d := ambientTest_bound (entry 0 1 2 : HF.Formula 3)
  have e := ambientTest_bound above
  have f : depth badF ≤ 150 := by decide +kernel
  have i : depth valueF ≤ 150 := by decide +kernel
  have j : depth (entry 0 1 2 : HF.Formula 3) ≤ 150 := by decide +kernel
  have k : depth above ≤ 150 := by
    simp only [above,depth_ex,depth_and,depth_rename,depth]
    decide +kernel
  rw [depth,depth] at a
  exact cons (a.trans (by omega)) (cons (b.trans (by omega)) (cons (c.trans (by omega))
    (cons (d.trans (by omega)) (cons (e.trans (by omega)) (show size [] ≤ 1970 by decide)))))

theorem gap_cost : size gapsTests ≤ 5050 := by
  have d : depth both ≤ 530 := by
    have a : depth stage ≤ 510 := by
      have x : depth stageCase ≤ 500 := by decide +kernel
      have y : depth (Q5Bounds.Theory.ordinalFormula 0 : HF.Formula 1) ≤ 10 := by decide
      have z : depth (.all (.imp (.mem 0 1) between) : HF.Formula 1) ≤ 10 := by decide
      rw [stage,depth_and,depth_and,show depth (.all stageCase) = depth stageCase + 1 from rfl]
      omega
    have b : depth limitStage ≤ 200 := by
      simp only [limitStage,above,depth,depth_and,depth_ex,depth_rename]
      decide +kernel
    rw [both,depth_and]
    omega
  have h := gapTests_size both
  have r := regular_cost
  have t := stageTests_size
  have k := size_append (gapTests both) regularTests
  have l := size_append (gapTests both ++ regularTests) stageTests
  rw [show (gapTests both).length = 3 by rfl] at k
  rw [show (gapTests both ++ regularTests).length = 8 by rfl] at l
  unfold gapsTests
  omega

end Q5Bounds.Q5.Lower.GraphKit.Orders
