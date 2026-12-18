import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableNeg
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftAtom

/-! # Atomic comparisons use the two child term rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

theorem Exact.asRelation (h : Exact Γ t f (Stage.Clause.rel (.var j) (.var k)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (s : Tree Γ t.slots f t.reg (.var k) y 3) : Alignment.Atomic Γ 2 a x y := by
  refine ⟨h.number,(Exact.reg (t:=t) v).number,(Exact.reg (t:=t) s).number,?_⟩
  cases h with
  | node _ eq l r =>
    cases l with
    | lit _ _ tag =>
      cases r with
      | node _ eq' i p =>
        rw [i.regEq v] at eq'
        cases p with
        | node _ eq'' b o =>
          rw [b.regEq s] at eq''
          cases o with
          | lit _ _ zero =>
            refine ⟨_,_,_,promote tag,promote eq,promote eq',?_⟩
            rw [if_pos rfl]
            exact ⟨_,promote zero,promote eq''⟩

theorem Exact.asEquality (h : Exact Γ t f (Stage.Clause.eq (.var j) (.var k)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (s : Tree Γ t.slots f t.reg (.var k) y 3) : Alignment.Atomic Γ 3 a x y := by
  refine ⟨h.number,(Exact.reg (t:=t) v).number,(Exact.reg (t:=t) s).number,?_⟩
  cases h with
  | node _ eq l r =>
    cases l with
    | lit _ _ tag =>
      cases r with
      | node _ eq' i p =>
        rw [i.regEq v,p.regEq s] at eq'
        exact ⟨_,_,_,promote tag,promote eq,promote eq',by rw [if_neg (by decide)]⟩

theorem Live.atomStep (run : Live Γ t f ρ μ z) (hj : j = 2 ∨ j = 3)
    (l : Alignment.Atomic Γ j a x y) (r : Alignment.Atomic Γ j b v w)
    (first : Pf Γ (μ.cell ρ false z x v) 0)
    (second : Pf Γ (μ.cell ρ false z y w) 0) :
    Pf Γ (μ.cell ρ true z a b) codePrice := by
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepAtom (N:=N) (V:=V) run.base run.ground
      run.frame (run.paid.tests _ List.mem_cons_self) (Refl.terms run.scope) hj l r first second) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedAtomic (head:=head) run.base run.ground
      run.frame hj l r first second) (by decide)
  | inst erase insert w s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepAtom run.base run.ground run.frame
      (run.paid.tests _ List.mem_cons_self) (Refl.terms run.scope) hj l r
      (Alignment.entryRow first) (Alignment.entryRow second)
    obtain ⟨_,_,_,tag,eq,_⟩ := l.code
    exact pad (Alignment.Directory.noTag data (contextAt run.scope)
      (k:=j) (by omega) (by omega) tag eq proof) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
