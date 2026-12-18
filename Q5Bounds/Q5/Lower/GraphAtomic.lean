import Q5Bounds.Q5.Lower.GraphWitness
import Q5Bounds.Q5.Lower.GraphTable
import Q5Bounds.Choice.AtomicConstruction

/-!
# Fixed cost of the actual atomic forcing tables

The only occurrence of the atomic predicate in the defining test is
under a renaming. Compute the extra depth once for an arbitrary input,
so the kernel never has to reduce a renamed forcing formula.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 Q5Bounds.Choice.SetForcing

theorem specF_depth (φ : HF.Formula 5) : depth (specF φ) = max 30 (depth φ) + 10 := by
  have code : depth (hasF 3 2 1 0 : HF.Formula 7) = 30 := by decide +kernel
  simp only [specF,Superhuge.both,depth,depth_and,depth_rename,code,Nat.zero_max]
  omega

theorem equal_depth : depth (specF atomic.equal) = 82 := by
  rw [specF_depth,show depth atomic.equal = 72 by decide +kernel]
  decide

theorem member_depth : depth (specF atomic.member) = 96 := by
  rw [specF_depth,show depth atomic.member = 86 by decide +kernel]
  decide

end Q5Bounds.Q5.Lower.GraphKit.Table
