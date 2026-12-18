import Q5Bounds.Q5.Lower.Frontend.CodeLine

/-! # Recognising the domain of the line interpreter

The single parameter U denotes the entire old part of the region.
All four closure conditions are evaluated in the ambient structure.
-/
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds)
open Superhuge (both subset)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private def downF : HF.Formula 1 :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))))

private def powersF : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (.mem 0 2) (.all (both (.mem 0 1) (subset 0 2))))))

private def commonF : HF.Formula 1 :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
    (ex (andF (.mem 0 3) (andF (subset 2 0) (subset 1 0)))))))

private def omegaF : HF.Formula 1 :=
  ex (andF (.mem 0 1) (andF (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (.all (both (.mem 0 1) (VonNeumannArithmetic.number 0)))))

def regionF : HF.Formula 1 :=
  andF downF (andF powersF (andF commonF omegaF))

theorem region_depth : GraphKit.depth regionF ≤ 800 := by decide +kernel

end Q5Bounds.Frontend.CodeInduction.Line
