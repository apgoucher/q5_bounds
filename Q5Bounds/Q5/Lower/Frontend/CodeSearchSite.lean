import Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
import Q5Bounds.Q5.Lower.Frontend.CodeReturnCheckFinish

/-! # Starting the arithmetic search at the returned condition -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line.Ground (orderAt)

def linked (extra : Form Env) : Form Env := (orderAt η).conj extra
end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
