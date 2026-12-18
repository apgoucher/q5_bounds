import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtra
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace

/-! # Completing the three comparison scans with their variable rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0
open Logic.Special.Counter (queryOutput shortRules Live Mode raiseTest)
open Logic.Special.Alignment (Directory)

namespace Logic.Special.Counter

theorem checkedRows : Checks := by
  apply ofClosure
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm
  obtain ⟨i,j,sp⟩ := data.span
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h)
    (t:=if k = 0 then o else x) (o:=o) (a:=a) (b:=b) (p:=p) (q:=q) (u:=u) (w:=w)
    (lookupBase.map data.scope) bounds sp.nr data.size data.factor data.value data.succ
    data.length sc
  have s := Live.shared (μ:=.inst false (k == 1) x a b) shortRules data.scope data.paid
    out.1 out.2 (Directory.plain data.table a b) data.stationary
  exact (s.inst out.1.lim
    (insertRule data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm)
    (fixedRule data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm)).pad (by simp only [Mode.cap]; decide)

end Logic.Special.Counter

namespace Logic.Vac

theorem checkedRows : Scan := by
  apply ofClosure
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm
  have out := queryOutput (f:=f) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (h:=h) (t:=e) (o:=o)
    (a:=f 10) (b:=f 10) (p:=a) (q:=b₀) (u:=z) (w:=w)
    A bounds data.span.nr data.nl data.nm data.nb data.step len sc
  have s := Live.shared (μ:=.inst true false e (f 10) c) shortRules data.active data.fees
    out.1 out.2 (Directory.filtered data.table data.path) (by intro eq; cases eq)
  exact (s.inst out.1.lim
    (insertRule data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm)
    (fixedRule data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm)).pad (by simp only [Mode.cap]; decide)

end Logic.Vac

namespace One.Counter

theorem checkedRows : Row.Unary.Alignment.Countertables := by
  refine fromClosures auxiliary ?_
  intro n Γ f head c d v x y N R l C M w data L Z l₀ D M₀ a r bounds sr sl sc sm
  have out := data.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (a:=a) (r:=r) bounds sc
  have s := Live.shared (μ:=.one head N) shortRules data.scope data.paid
    out.1 out.2 data.data trivial
  exact (s.unary out.1.lim
    (raiseTest (headRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (skipRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (shiftRule data L Z l₀ D M₀ a r bounds sr sl sc sm))
    (raiseTest (noReplace data L Z l₀ D M₀ a r bounds sr sl sc sm))).pad (by simp only [Mode.cap]; decide)

end One.Counter
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
