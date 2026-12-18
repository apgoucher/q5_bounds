import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTable
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrd

/-! The four hypotheses for transferring the rank bound to the upper section. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0 CodeInduction
open Order.Compose (sub)
open Order.Compose
open Line.Ground (inductionF)

def cutFrame : List (HF.Formula 3) :=
  [sub 0 1,Rho.rank 1 2,Order.closed 3 (inductionF (Rho.F 0)),
    Order.closed 3 (PureZFCore.sentence .extensionality)] ++ Stored.theory 3

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
