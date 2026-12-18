import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename

/-! # Constructing the graph of the compiler's polynomial bound

The input expressions may contain arbitrarily many earlier operations.
The proof uses their graphs at the two supplied witnesses. Every binary
application introduces exactly those witnesses into the graph, including
repeated operands such as the two occurrences in a square. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename Slots)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a b : Arg B}
  {x y z X Y xx yy xy p q u r c : Fin n}

theorem liftGraph {f : Fin n → Fin m} (i : Force.extend f Γ Δ) (g : Pf Γ (valueAt s x a) d) :
    Pf Δ (valueAt (Search.Reflection.reindex s f) (f x) a) d := by
  have t := carry i g
  rwa [Search.Reflection.move] at t

theorem appAdd (l : Build Γ (valueAt s x a) AddSeed.K d)
    (r : Build Γ (valueAt s y b) AddSeed.K e) (h : Pf Γ (plus x y z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.plus a b)) AddSeed.K (max d (max e 24+24)+48) := by
  rw [valueAt,MatrixEval.Limited.plus,SetArithmetic.graph]
  change Build Γ (ex (ex (andF (valueAt s.up.up 1 a)
    (andF (valueAt s.up.up 0 b) (plus 1 0 z.succ.succ))))) _ _
  apply Build.two (d:=max d (max e 24+24)+24) x y
  rw [Line.rename_and,Line.rename_and,Search.Reflection.move,Search.Reflection.move]
  exact l.and (r.and (done h))

theorem appMul (l : Build Γ (valueAt s x a) AddSeed.K d)
    (r : Build Γ (valueAt s y b) AddSeed.K e) (h : Pf Γ (prodF x y z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.times a b)) AddSeed.K (max d (max e 24+24)+48) := by
  rw [valueAt,MatrixEval.Limited.times,SetArithmetic.graph]
  change Build Γ (ex (ex (andF (valueAt s.up.up 1 a)
    (andF (valueAt s.up.up 0 b) (prodF 1 0 z.succ.succ))))) _ _
  apply Build.two (d:=max d (max e 24+24)+24) x y
  rw [Line.rename_and,Line.rename_and,Search.Reflection.move,Search.Reflection.move]
  exact l.and (r.and (done h))

theorem appSucc (l : Build Γ (valueAt s x a) AddSeed.K d) (h : Pf Γ (successor x z) 24) :
    Build Γ (valueAt s z (MatrixEval.Limited.succ a)) AddSeed.K (max d 24 + 36) := by
  rw [valueAt,MatrixEval.Limited.succ,SetArithmetic.graph]
  change Build Γ (ex (andF (valueAt s.up 0 a) (successor 0 z.succ))) _ _
  apply Build.one (d:=max d 24+24) x
  rw [Line.rename_and,Search.Reflection.move]
  exact l.and (done h)

theorem polynomial (g : Pf Γ (valueAt s X a) d) (h : Pf Γ (valueAt s Y b) d)
    (x₂ : Pf Γ (prodF X X xx) 24) (y₂ : Pf Γ (prodF Y Y yy) 24)
    (xy' : Pf Γ (prodF X Y xy) 24) (p' : Pf Γ (plus xx yy p) 24)
    (u' : Pf Γ (plus X Y u) 24) (q' : Pf Γ (plus xy u q) 24)
    (r' : Pf Γ (plus p q r) 24) (c' : Pf Γ (successor r c) 24) :
    Build Γ (valueAt s c (MatrixEval.Limited.cap a b)) AddSeed.K (d+400) := by
  have left := appAdd (appMul (done g) (done g) x₂) (appMul (done h) (done h) y₂) p'
  have right := appAdd (appMul (done g) (done h) xy') (appAdd (done g) (done h) u') q'
  intro cost
  exact pad (appSucc (appAdd left right r') c' cost) (by omega)

theorem fill (s : Slots B [] n) (c : Fin n) (a : Arg B) :
    rename (atSlot c) (valueAt s.up 0 a) = valueAt s c a := by
  rw [Search.Reflection.move]
  rfl

namespace Scan

theorem prepareGuard {z c : Fin n} (A : Commutative.Facts Γ) (w : Build Γ (valueAt s c a) AddSeed.K d)
    (nx : Pf Γ (number z) 512) (ny : Pf Γ (number c) 512) (lt : Pf Γ (.mem z c) e)
    (sm : depth (valueAt s.up 0 a) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 a)) (e+(d+67000)) := by
  have g : Pf Γ (rename (atSlot c) (valueAt s.up 0 a)) d := by
    rw [fill]
    apply w
    apply priced
    rw [← fill s c,depth_rename]
    exact sm.trans (by decide)
  let P := HF.Formula.mem z c
  have r := cmpFromGraph (A.map (Force.addContext Γ P)) (extra P nx) (extra P ny)
      (get List.mem_cons_self) (extra P g) sm
  exact r.inlineProof lt

end Scan

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
