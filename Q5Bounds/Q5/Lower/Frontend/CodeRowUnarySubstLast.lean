import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLastGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeaf
import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstCons

/-! # Extending lookups and assignments by one vector cell

Both clauses use the same computed pair and successor. The semantic
steps receive their exact arithmetic witnesses. The resulting row
is written at the coordinates of that computation.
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
open Row.Unary.Subst.Finite (fieldMap)
open Source.Forcing.Arithmetic.Test (tagged pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Row.Unary.Subst (valid stable validMap stableMap getMap)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {N V L R z a b x y i c : Fin n} {p : P}

open Row.Unary.Subst.Leaf (tail more)

set_option maxHeartbeats 550000 in
private theorem Scan.withCons (w : Scan Γ t f ρ N V L R z a b x y)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ c h i, Pf Δ (number c) 512 → Pf Δ (tagged 1 c h) 0 →
      Pf Δ (pairF (g a) (g b) h) 0 → Pf Δ (successor (g x) i) 0 →
      Tree Δ t.slots (g ∘ f) t.reg consExpr c 3 → Tree Δ t.slots (g ∘ f) t.reg succExpr i 3 →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+40000+14000) := by
  refine w.book.withCode (p:=p) (j:=1) (a:=a) (b:=b) (α:=.var 16) (β:=.var 17)
    (d:=d+40000) (by decide) (.reg w.ra w.na) (.reg w.rb w.nb) ?_
  intro u Δ g e c h nc _ tag pr cell
  have v := w.map e
  refine v.book.withNext (p:=p) (x:=g x) (d:=d) (.reg v.rx v.nx) ?_
  intro u' Θ l j i step next
  have code := MP.Tag.mapTag j tag
  have pair := MP.Tag.mapPair j pr
  have val := cell.map j
  rw [← Function.comp_assoc l g f] at val next ⊢
  exact body (g:=l ∘ g) (Force.comp e j) (l c) (l h) i (MP.numMap j nc) code pair step val next

theorem Scan.tailRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.tail) (2^237+2^235+2^232) := by
  refine Fits.pad (w.book.premise (p:=Sub.tailResult) (j:=2) (z:=b) (a:=x) (b:=y) (α:=Aux.bE) (β:=Aux.xE) (γ:=Aux.yE)
    (d:=2^235+2^224+40006+40000+14000) (by decide)
    (Coordinate.reg w.rb (by decide)) (Coordinate.reg w.rx (by decide))
    (Coordinate.reg w.ry (by decide)) w.nb w.nx w.ny ?_) (by decide)
  intro Δ e slot
  have old : Pf Δ (getF b x y) 0 := slot
  refine (w.map e).withCons (p:=Sub.tailResult) (d:=2^235+2^224+40006) ?_
  intro u Θ g j c h i nc tag pr step cell next
  have v := w.map (Force.comp e j)
  have t := carry j old
  rw [getMap] at t
  have ok := tail v.book.scope v.book.paid (v.na.enlarge (by decide) le_rfl)
    (v.nb.enlarge (by decide) le_rfl) (v.nx.enlarge (by decide) le_rfl) nc tag pr step t
  exact v.tailResult cell next ok

private theorem Scan.extendRow (w : Scan Γ t f ρ N V L R z a b x y)
    (hd : Pf Γ (stable (ρ (site 2)) (ρ (site 4)) a) 0)
    (tl : Pf Γ (valid (ρ (site 2)) (ρ (site 4)) x b) 0) :
    Fits Γ (t.view f Sub.moreResult) (2^237+2^235+2^224+40004+40000+14000) := by
  refine w.withCons (p:=Sub.moreResult) (d:=2^237+2^235+2^224+40004) ?_
  intro u Δ g j c h i nc tag pr step cell next
  have v := w.map j
  have first := carry j hd
  have last := carry j tl
  rw [stableMap] at first
  rw [validMap] at last
  have ok := more v.book.scope v.book.paid (v.na.enlarge (by decide) le_rfl)
    (v.nb.enlarge (by decide) le_rfl) (v.nx.enlarge (by decide) le_rfl) nc tag pr step first last
  exact v.moreResult cell next ok

theorem Scan.moreRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.more) (2^237+2^235+2^232) := by
  let H := P.imp (row 4 Aux.xE Aux.bE Aux.zE) Sub.moreResult
  refine Fits.pad (w.book.premise (p:=H) (j:=3) (z:=z) (a:=a) (b:=z) (α:=Aux.zE) (β:=Aux.aE) (γ:=Aux.zE)
    (d:=2^237+2^235+2^224+100000) (by decide)
    (Coordinate.lit w.literal (by decide)) (Coordinate.reg w.ra (by decide))
    (Coordinate.lit w.literal (by decide)) w.nz w.na w.nz ?_) (by decide)
  intro Δ e hd
  have v := w.map e
  refine Fits.pad (v.book.premise (p:=Sub.moreResult) (j:=4) (z:=x) (a:=b) (b:=z) (α:=Aux.xE) (β:=Aux.bE) (γ:=Aux.zE)
    (d:=2^237+2^235+2^224+40004+40000+14000) (by decide)
    (Coordinate.reg v.rx (by decide)) (Coordinate.reg v.rb (by decide))
    (Coordinate.lit v.literal (by decide)) v.nx v.nb v.nz ?_) (by decide)
  intro Θ j tl
  have first := carry j hd
  rw [entry,fieldMap] at first
  exact (v.map j).extendRow first tl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
