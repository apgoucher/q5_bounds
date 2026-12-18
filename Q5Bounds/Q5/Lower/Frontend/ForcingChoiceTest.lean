import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.TermRows
import Q5Bounds.Q5.Lower.GraphWitness

/-! # The first assigned child of a family member at a small head -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Selector
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (rename)
open Atomic (five)

def hitF {n} (C R σ h i t X : Fin n) : HF.Formula n :=
  andF (rename (five h t X C R) atomic.member)
    (ex (andF (.mem 0 C.succ) (andF (entry R.succ h.succ 0)
      (ex (andF (empty 0) (Term.hasF 1 σ.succ.succ i.succ.succ t.succ.succ 0))))))

def possibleF {n} (C R σ S p X i : Fin n) : HF.Formula n :=
  ex (ex (andF (.mem 1 C.succ.succ) (andF (entry R.succ.succ 1 p.succ.succ)
    (andF (.mem 0 S.succ.succ)
      (hitF C.succ.succ R.succ.succ σ.succ.succ 1 i.succ.succ 0 X.succ.succ)))))

/-- Inside the binders the slots are X, i, h, t, tag, pair, A, S, σ, C, R. -/
def selectorF : HF.Formula 6 :=
  ex <| ex <| ex <| andF (ordered 1 2 3) <| andF (doubleton 0 0 2) <|
  andF (.mem 0 7) <| andF (.mem 1 5) <| ex <| ex <|
  andF (.mem 1 8) <| andF (.mem 0 7) <|
  andF (rename (five 2 0 6 9 10) atomic.member) <|
  andF (hitF 9 10 8 2 1 3 0)
    (.all (.imp (.mem 0 2) (.imp (possibleF 10 11 9 8 3 1 0) .bot)))

theorem selectorDepth : depth selectorF ≤ 160 := by
  simp only [selectorF,possibleF,hitF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Selector
end
