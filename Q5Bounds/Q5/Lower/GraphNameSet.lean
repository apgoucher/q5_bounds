import Q5Bounds.Choice.RankNames
import Q5Bounds.Q5.Lower.UniformOrders

/-! # A uniform name carrier in the pure membership language

Use the same singleton tags as the full iteration. A single ground
set closed under children certifies the hereditary condition. -/
noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.NameTests
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open private Q5Bounds.Choice.SetForcing.RankNames.hereditary
  from Q5Bounds.Choice.RankNames

def eligible : HF.Formula 2 :=
  andF (Orders.inLevelF 0 1)
    (ex (andF (rename (two 0 2) (Orders.setF Orders.carrierF))
      (Q5Bounds.Choice.SetForcing.RankNames.hereditary 1 0)))

def nameSet := Orders.setF eligible

theorem eligible_depth : depth eligible ≤ 450 := by
  have ca : depth Orders.carrierF ≤ 420 :=
    (Orders.dep_relation (1 : Fin 2) 0 0).trans (show 380 ≤ 420 by decide)
  have decl := Orders.dep_set Orders.carrierF ca
  have tagged : depth (Q5Bounds.Choice.SetForcing.RankNames.hereditary 1 0 : HF.Formula 3)
      ≤ 200 := by decide +kernel
  have rank := Orders.dep_in (0 : Fin 2) 1
  simp only [eligible,depth_and,depth_ex,depth_rename]
  omega

private theorem set_depth (φ : HF.Formula 2) (h : depth φ ≤ 450) :
    depth (Orders.setF φ) ≤ 460 := by
  simp only [Orders.setF,depth,depth_and,depth_rename]
  omega

theorem names_depth : depth nameSet ≤ 460 := set_depth _ eligible_depth

end Q5Bounds.Q5.Lower.GraphKit.NameTests
