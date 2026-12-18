import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstScan

/-! # Guards on the two vector extension rows

The lookup and validity tests use the same pair and the same successor.
Their guards are introduced in different orders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate)
open Recognize (site)
open Source.Forcing.Arithmetic.Test (tagged pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (valid stable validMap stableMap getMap)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {N V L R z a b x y i c : Fin n} {p : P}

private theorem safeCell : avoids 11 consExpr := by
  change True ∧ (16 ≠ (11:Nat) ∧ 17 ≠ (11:Nat))
  decide

private theorem safeSuccessor : avoids 11 succExpr := by
  change (18 ≠ (11:Nat)) ∧ True
  decide

def tailResult := guardAt consExpr (guardAt succExpr
  (guardAt Aux.yE (row 2 consExpr succExpr Aux.yE)))

def moreResult := guardAt succExpr (guardAt consExpr (row 4 succExpr consExpr Aux.zE))

theorem Scan.tailResult (w : Scan Γ t f ρ N V L R z a b x y)
    (cell : Tree Γ t.slots f t.reg consExpr c 3)
    (next : Tree Γ t.slots f t.reg succExpr i 3)
    (ok : Pf Γ (getF c i y) (2^235)) :
    Fits Γ (t.view f tailResult) (2^235+2^224+40006) := by
  refine w.book.guard (d:=2^235+2^224+40004) cell safeCell ?_
  intro Δ e _ fc
  refine (w.map e).book.guard (d:=2^235+2^224+40002) (next.map e) safeSuccessor ?_
  intro Θ j _ fi
  have u := w.map (Force.comp e j)
  refine u.book.guard (d:=2^235+2^224+40000) (z:=y) (.reg u.ry u.ny) (show (19:Nat) ≠ 11 by decide) ?_
  intro Ξ l _ fy
  have k := Force.comp (Force.comp e j) l
  have pr := carry k ok
  rw [getMap] at pr
  exact (w.map k).book.write (j:=2) (by decide) ((fc.map j).map l) (fi.map l) fy pr

theorem Scan.moreResult (w : Scan Γ t f ρ N V L R z a b x y)
    (cell : Tree Γ t.slots f t.reg consExpr c 3)
    (next : Tree Γ t.slots f t.reg succExpr i 3)
    (ok : Pf Γ (valid (ρ (site 2)) (ρ (site 4)) i c) (2^237+2^235)) :
    Fits Γ (t.view f moreResult) (2^237+2^235+2^224+40004) := by
  refine w.book.guard (d:=2^237+2^235+2^224+40002) next safeSuccessor ?_
  intro Δ e _ fi
  refine (w.map e).book.guard (d:=2^237+2^235+2^224+40000) (cell.map e) safeCell ?_
  intro Θ j _ fc
  have k := Force.comp e j
  have u := w.map k
  have pr := carry k ok
  rw [validMap] at pr
  exact u.book.write (j:=4) (by decide) (fi.map j) fc u.empty pr

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
