import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFirst

/-! # Transfer test for graphs from a predecessor into κ

Only the rows where both coordinates lie below κ have to stay fixed.
No assertion about the image of an arbitrary name is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (bijective)

variable {n : Nat}

def unchanged (g G k : Fin n) : HF.Formula n :=
  .all (.all (.imp (.mem 1 k.succ.succ) (.imp (.mem 0 k.succ.succ)
    (.imp (entry g.succ.succ 1 0) (entry G.succ.succ 1 0)))))

def lifted (a g k l : Fin n) : HF.Formula n :=
  ex (andF (bijective 0 a.succ l.succ) (unchanged g.succ 0 k.succ))

def moves (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ)
    (.all (.imp (bijective 0 1 k.succ.succ)
      (lifted 1 0 k.succ.succ l.succ.succ))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
