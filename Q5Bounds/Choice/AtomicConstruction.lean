import Q5Bounds.Choice.InternalForcing

/-! The formulas defining equality and membership of names. -/

namespace Q5Bounds.Choice.SetForcing

open LaverWA0 VonNeumannArithmetic

namespace Certificate

variable {n : ℕ}

def belowF (q p c d : Fin n) : HF.Formula n :=
  andF (.mem q c) (entry d q p)

def activeF (p x y c d : Fin n) : HF.Formula n :=
  ex (andF (entry y.succ x.succ 0) (orF (empty 0)
    (ex (andF (doubleton 0 0 1) (andF (.mem 0 c.succ.succ)
      (belowF p.succ.succ 0 c.succ.succ d.succ.succ))))))

def tripleF (g p x y : Fin n) : HF.Formula n :=
  ex (andF (ordered x.succ y.succ 0) (entry g.succ p.succ 0))

-- Under the quantifiers, slots 0,1,2 are the child u and the two
-- successive extensions s and q. The formula at the end compares x and u.
private def claimsF (p y c d : Fin n) (same : HF.Formula (n+3)) : HF.Formula n :=
  .all (.imp (belowF 0 p.succ c.succ d.succ)
    (ex (andF (belowF 0 1 c.succ.succ d.succ.succ)
      (ex (andF (activeF 1 0 y.succ.succ.succ c.succ.succ.succ d.succ.succ.succ) same)))))

private def sideF (g p x y c d : Fin n) : HF.Formula n :=
  .all (.imp (belowF 0 p.succ c.succ d.succ)
    (.all (.imp (activeF 1 0 x.succ.succ c.succ.succ d.succ.succ)
      (claimsF 1 y.succ.succ c.succ.succ d.succ.succ
        (tripleF g.succ.succ.succ.succ.succ 1 3 0)))))

private def goodF (g c d : Fin n) : HF.Formula n :=
  let side := sideF g.succ.succ.succ 2
  .all (.all (.all (.imp (tripleF g.succ.succ.succ 2 1 0)
    (andF (side 1 0 c.succ.succ.succ d.succ.succ.succ)
          (side 0 1 c.succ.succ.succ d.succ.succ.succ)))))

private def equalF (p x y c d : Fin n) : HF.Formula n :=
  ex (andF (goodF 0 c.succ d.succ) (tripleF 0 p.succ x.succ y.succ))

private def memberF (p x y c d : Fin n) : HF.Formula n :=
  claimsF p y c d (equalF 1 x.succ.succ.succ 0 c.succ.succ.succ d.succ.succ.succ)

end Certificate

open Certificate

/-- One fixed pair of pure formulas works for all ground models and all
set-coded preorders, regardless of external well-foundedness. -/
def atomic : Atomic where
  equal := equalF 0 1 2 3 4
  member := memberF 0 1 2 3 4

end Q5Bounds.Choice.SetForcing
