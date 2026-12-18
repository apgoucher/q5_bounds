import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPacket
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstWire
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstInit
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLast
import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstShared

/-! # Closing the five-field substitution table

The six vector and stability clauses are checked in one frame.
On the six-register scan, exactly one of the four variable clauses
is active. The remaining comparisons use the common table rules.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

open Trail (Stage)
open Trail.Stage (Test)
open Row.Unary.Subst (Countertables)
open Logic.Special.Counter (raiseTest remainingPrice)

theorem Scan.allRows : Scan.Run := by
  intro B n m Γ t f ρ N V L R z a b x y w
  exact (Stage.both w.firstRow (Stage.both w.tailRow (Stage.both w.freeRow
    (Stage.both w.appRow (Stage.both w.nilRow w.moreRow))))).pad (by decide)

theorem checkedRows (run : Need fun Γ L σ => Stage.Shared Γ check σ L (2^237)) :
    Countertables := by
  apply tables
  intro n Γ f formula c d v x y z R l C M w u L Z l₀ D M₀ r b sr sl sc sm
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have repl : Test Γ check σ L Stage.Clause.replace remainingPrice :=
    replaceRule u L Z l₀ D M₀ r b sr sl sc sm
  have aux := scanPacket Scan.allRows u L Z l₀ D M₀ r b sr sl sc sm
  have shared : Stage.Shared Γ check σ L (2^237) := run u L Z l₀ D M₀ r b sr sl sc sm
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) b sc
  have hd : Test Γ check σ L Stage.Clause.head remainingPrice := by
    unfold Stage.Clause.head
    exact inactive (j:=29) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  have sk : Test Γ check σ L Stage.Clause.skip remainingPrice := by
    unfold Stage.Clause.skip
    exact inactive (j:=29) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  have sh : Test Γ check σ L Stage.Clause.shift remainingPrice := by
    unfold Stage.Clause.shift
    exact inactive (j:=30) (by decide) u L Z l₀ D M₀ r b sr sl sc sm
  exact ⟨aux,(shared.unary out.1.lim (raiseTest hd) (raiseTest sk)
    (raiseTest sh) (raiseTest repl)).pad (by decide),
    u.failed L Z l₀ D M₀ r⟩

theorem actualSubstitution : Row.Unary.Subst.Countertables := checkedRows shared

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
