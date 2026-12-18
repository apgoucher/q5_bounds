import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRules

/-! # The last test for ruling out a container -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution)
open Source.Forcing.Realize

def rejection : HF.Formula 6 := atomic.translate (.imp solution .bot) 0 1 2 Atomic.slots

theorem rejectionSize : depth rejection ≤ 580 := by
  have sz : depth (.imp solution .bot) ≤ 120 := by decide +kernel
  exact (Critical.forceDepth (.imp solution .bot) 0 1 2 Atomic.slots).trans (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
