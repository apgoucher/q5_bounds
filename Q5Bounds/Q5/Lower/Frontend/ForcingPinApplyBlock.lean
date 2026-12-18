import Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyRules

/-! # A four-witness allocation for both mixed conditions and the check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Pin (P)
open GraphKit.Orders (cutF)
namespace Five

def middleSlots (i : Fin 10) : Fin 23 :=
  match i.val with
  | 0 => 21
  | 1 => 12
  | 2 => 10
  | 3 => 6
  | 4 => 11
  | 5 => 7
  | 6 => 14
  | 7 => 3
  | 8 => 15
  | _ => 17

def lastSlots (i : Fin 10) : Fin 23 :=
  match i.val with
  | 0 => 12
  | 1 => 8
  | 2 => 6
  | 3 => 4
  | 4 => 7
  | 5 => 5
  | 6 => 14
  | 7 => 2
  | 8 => 16
  | _ => 19

/-- The first four slots hold the check name, the domain of names,
the last mix and the middle mix. Each group of eight laws is shared
by every subsequent extension. -/
def block : HF.Formula 23 :=
  andF (.mem 3 6) <| andF (.mem 2 4) <| andF (cutF 2 19 3) <|
    andF (rename (two 1 20) NameTests.nameSet) <| andF (inputAt 0 22) <|
    andF (.mem 0 1) <| andF (rename middleSlots Saved.laws) (rename lastSlots Saved.laws)

private theorem depthEight {a b c d e f g h : HF.Formula 23}
    (x : depth a ≤ 460) (y : depth b ≤ 460) (z : depth c ≤ 460)
    (w : depth d ≤ 460) (i : depth e ≤ 460) (j : depth f ≤ 460)
    (k : depth g ≤ 460) (l : depth h ≤ 460) :
    depth (andF a (andF b (andF c (andF d (andF e (andF f (andF g h))))))) ≤ 500 := by
  simp only [depth_and]
  omega

theorem blockDepth : depth block ≤ 500 := by
  apply depthEight
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (Orders.dep_cut ..).trans (by decide)
  · exact (depth_rename (two 1 20) NameTests.nameSet).le.trans NameTests.names_depth
  · exact (depth_rename (three 0 22 22) Checks.formula).le.trans (Checks.small.trans (by decide))
  · exact Nat.zero_le _
  · exact (depth_rename middleSlots Saved.laws).le.trans (Saved.lawsDepth.trans (by decide))
  · exact (depth_rename lastSlots Saved.laws).le.trans (Saved.lawsDepth.trans (by decide))

private theorem cap {p : HF.Formula 23} (a : depth p ≤ 500) :
    price (telescope 19 4 p) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem blockPrice : price (telescope 19 4 block) + 64 ≤ K := cap blockDepth
end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
