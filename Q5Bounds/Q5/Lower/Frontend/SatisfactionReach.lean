import Q5Bounds.Q5.Lower.Frontend.SatisfactionDefine

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two)
variable {n : Nat}

def mult (l M : Fin n) : Formula n :=
  .and (.lt (.lit 0) (.var M)) (.all (.imp (.lt (.var 0) (.var l.succ))
    (.some (.eq (.mul (.succ (.var 1)) (.var 0)) (.var M.succ.succ)))))

def addr (i : Fin n) : Term n := .pair (.lit 0) (.pair (.var i) (.pair (.lit 0) (.lit 0)))

def marked (l M d i : Fin n) : Formula n :=
  .and (.lt (addr i) (.var l))
    (.some (.eq (.mul (.succ (.mul (.var M.succ) (.succ (addr i.succ)))) (.var 0))
      (.var d.succ)))

def edge (k v y : Fin n) : Formula n :=
  .or (.and (.or (.eq (.var k) (.lit 29)) (.eq (.var k) (.lit 30))) (.eq (.var v) (.var y)))
    (.some (.some (.and (.eq (.var v.succ.succ) (.pair (.var 1) (.var 0)))
      (.or (.and (.eq (.var k.succ.succ) (.lit 28))
        (.or (.eq (.var 1) (.var y.succ.succ)) (.eq (.var 0) (.var y.succ.succ))))
        (.and (.eq (.var k.succ.succ) (.lit 31)) (.eq (.var 0) (.var y.succ.succ)))))))

def follows (i y : Fin n) : Formula n := .some (.some (.some
  (.and (.eq (.var i.succ.succ.succ) (.pair (.var 2) (.pair (.var 1) (.var 0))))
    (edge 1 0 y.succ.succ.succ))))

def reach : Formula 2 :=
  .some (.some (.some (.and (mult 2 1)
    (.and (marked 2 1 0 3) (.and (marked 2 1 0 4)
      (.all (.imp (marked 3 2 1 0)
        (.imp (.imp (.eq (.var 0) (.var 5)) (.lt (.lit 0) (.lit 0)))
          (.some (.and (follows 1 0) (marked 4 3 2 0)))))))))))

def head : Formula 2 := .some (.some (.eq (.var 2) (.pair (.pair (.var 1) (.var 3)) (.var 0))))

def leaf : Formula 1 := .some (.some (.some (.and
  (.eq (.var 3) (.pair (.var 2) (.pair (.var 1) (.var 0)))) (.lt (.var 1) (.lit 28)))))

def pairAt (p : Formula 2) (x y : Fin n) : HF.Formula n := p.compile (two x y)

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
end
