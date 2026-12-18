import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeaf
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafBase

/-! # Four substitution-table checks

The head and empty-vector checks need no previous row. Application
reads stability of the argument in row 3 of this very table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open Row.Unary.Subst
open Aux (aE bE xE yE zE)
variable {x y : Fin n}

theorem Scan.firstRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.first) (2^236) := by
  refine Fits.pad (w.book.withCode (j:=1) (a:=a) (b:=b) (α:=aE) (β:=bE)
    (p:=Aux.first) (d:=2^235+2^226+10) (by decide)
    (.reg w.ra w.na) (.reg w.rb w.nb) ?_) (by decide)
  intro u Δ g e c h nc _ tag pr tree
  have q := w.map e
  refine q.book.guard (d:=2^235+2^226+8) tree
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩ ?_
  intro Θ j lt fc
  have p := q.map j
  have ta : Tree Θ t.slots (g ∘ f) t.reg (.var 16) (g a) 3 := .reg p.ra p.na
  have bound := Tree.firstLess (t:=t) p.book.base (tree.map j) ta p.book.radius.numeric lt
  have h₀ := Leaf.first p.book.scope p.book.paid
    (p.na.enlarge (by decide) le_rfl) (p.nb.enlarge (by decide) le_rfl)
    (MP.numMap j nc) (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) p.zero
  exact (p.book.write (j:=2) (by decide) fc p.empty
    ⟨ta,bound,show 16 ≠ (11:Nat) by decide⟩ h₀).pad (by decide)

theorem Scan.freeRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.free) (2^236) := by
  refine Fits.pad (skipPremise (t:=t) (f:=f) (q:=guardAt freeExpr (row 3 zE freeExpr zE))
    (d:=2^235+2^227) (.lt aE (.var 9)) ?_) (by decide)
  intro size
  refine pad (atVariable (t:=t) (f:=f) (j:=1) (α:=aE) (i:=a) (d:=2^235+2^226+10)
    w.book.base (by decide) (.reg w.ra w.na) size ?_) (by decide)
  intro u Δ g e c nc tag tree
  have q := w.map e
  have out : Fits Δ (t.view (g ∘ f) (guardAt freeExpr (row 3 zE freeExpr zE)))
      (2^235+2^226+10) := by
    refine q.book.guard (d:=2^235+2^226+8) tree ⟨trivial,show 16 ≠ (11:Nat) by decide⟩ ?_
    intro Θ j _ fc
    have p := q.map j
    have h := Leaf.free p.book.scope p.book.paid
      (p.na.enlarge (by decide) le_rfl) (MP.numMap j (nc.enlarge (by decide) (by decide)))
      (MP.Tag.mapTag j tag)
    exact (p.book.write (j:=3) (by decide) p.empty fc p.empty h).pad (by decide)
  rw [Stage.view,Line.rename_comp]
  exact out (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem Scan.appRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.app) (2^236) := by
  refine Fits.pad (w.book.premise (j:=3) (p:=guardAt appExpr (row 3 zE appExpr zE)) (d:=2^235+2^227) (by decide)
    (Coordinate.lit (j:=0) w.literal (by decide)) (Coordinate.reg w.ra (by decide))
    (Coordinate.lit (j:=0) w.literal (by decide)) w.nz w.na w.nz ?_) (by decide)
  intro Θ i stableA
  change Pf Θ (stable (ρ (site 2)) (ρ (site 4)) a) 0 at stableA
  have p := w.map i
  refine Fits.pad (p.book.withCode (j:=2) (α:=aE) (β:=zE) (a:=a) (b:=z)
    (p:=guardAt appExpr (row 3 zE appExpr zE)) (d:=2^235+2^226+10) (by decide)
    (.reg p.ra p.na) (.lit (j:=0) p.nz (by decide) p.zeroLit.arithmetic) ?_)
    (by decide)
  intro u Δ g e c h nc nh tag pr tree
  have q := p.map e
  refine q.book.guard (d:=2^235+2^226+8) tree
    ⟨trivial,show 16 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro Ξ j _ fc
  have r := q.map j
  have st := carry (Force.comp e j) stableA
  rw [stableMap] at st
  have h₀ := Leaf.app r.book.scope r.book.paid
    (r.na.enlarge (by decide) le_rfl) (MP.numMap j nc) (MP.numMap j nh)
    (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) r.zero st
  exact (r.book.write (j:=3) (by decide) r.empty fc r.empty h₀).pad (by decide)

theorem Scan.nilRow (w : Scan Γ t f ρ N V L R z a b x y) :
    Fits Γ (t.view f Aux.nil) (2^236) := by
  have h := Leaf.nil w.book.scope w.book.paid w.zero
  exact (skipPremise (.lt zE (.var 14))
    (w.book.write (j:=4) (by decide) w.empty w.empty w.empty h)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
