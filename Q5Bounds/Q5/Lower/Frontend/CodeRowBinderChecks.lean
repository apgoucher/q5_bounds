import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssemble

/-! # Register comparisons in the unary rejection test

The header and the payload share the same assignment of the eight
witness registers. In the generalisation branch the tag demands a
universal quantifier in the conclusion.
-/
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower.MatrixEval (E P)
open Q5Bounds.Q5.Lower.MatrixEval.Coding (pair)

def header : P :=
  .eq (.var 6) (pair (E.var 9) (pair (E.var 10) (pair (E.var 11) (.var 12))))

def child : E := pair (pair (E.var 13) (pair (E.var 14) (.var 15))) (.var 16)

def premise : P := .eq (.var 8) child

def universal : P := .eq (.var 10) (.lit 9)

def required : P :=
  .both (.eq (.var 13) (.bin .add (.var 9) (.lit 1)))
    (.both (.imp (Trail.Loaded.tag 29) (.both universal (.eq (.var 11) (.var 14))))
      (.imp (Trail.Loaded.tag 30) (.eq (.var 10) (.var 14))))

def direct : P :=
  .both premise (.both (.either (Trail.Loaded.tag 29) (Trail.Loaded.tag 30)) (.neg required))

def substitution : P :=
  let v := pair (E.var 17) (.var 18)
  .both (Trail.Loaded.tag 31) (.ex 17 (.ex 18 (.both (.eq (.var 8) (pair v child))
    (.neg (.both (.eq (.var 10) (.var 14))
      (.both (.imp (.eq (.var 13) (.lit 0)) (.eq v (.lit 0)))
        (.imp (.lt (.lit 0) (.var 13)) (.eq (.var 17) (.lit 1)))))))))

def checks : P := .both header (.either direct substitution)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
