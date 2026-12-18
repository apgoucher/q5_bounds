import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # The four closed laws used in decoding pairs -/
namespace Q5Bounds.Frontend.SetProof.Order
open LaverWA0

def eqRefl : HF.Formula 0 := .all (.eq 0 0)
def eqSymm : HF.Formula 0 := .all (.all (.imp (.eq 1 0) (.eq 0 1)))
def eqTrans : HF.Formula 0 := .all (.all (.all
  (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))))
def eqMem : HF.Formula 0 := .all (.all (.all (.all
  (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))))

structure Equality (Ω : List (HF.Formula 1)) : Prop where
  refl : closedAtInput eqRefl ∈ Ω
  symm : closedAtInput eqSymm ∈ Ω
  trans : closedAtInput eqTrans ∈ Ω
  mem : closedAtInput eqMem ∈ Ω

end Q5Bounds.Frontend.SetProof.Order
