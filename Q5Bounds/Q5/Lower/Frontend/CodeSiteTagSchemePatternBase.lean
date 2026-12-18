import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData

/-! # Shared shapes for the Separation and Collection codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open MatrixEval (E Coding)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (sepAt collAt)
open Row.Rejection.Probe.Calc (avoids)

local instance : Coding Pattern := ⟨.lit, .node⟩

def wrapped (k : Bool) : Pattern := if k then collAt .x .y else sepAt .x

def outline (k : Bool) : E :=
  if k then collAt (.var 16) (.var 17) else sepAt (.var 16)

def atRegisters (p : Pattern) := p.read (.var 16 : E) (.var 17) (.var 16) (.var 17)

theorem wrapEq (k : Bool) : atRegisters (wrapped k) = outline k := by
  cases k <;> rfl

theorem avoidsOutline (k : Bool) : avoids 11 (outline k) := by
  rw [←wrapEq]
  generalize wrapped k = p
  induction p with
  | x | z => exact show (16 : Nat) ≠ 11 by decide
  | y | w => exact show (17 : Nat) ≠ 11 by decide
  | lit _ => exact trivial
  | node _ _ l r => exact ⟨l,r⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
