import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraGuard

/-! # All six auxiliary rules for generalisation and weakening

The vector operations occupy labels 2, 3 and 4. The same writer works
for both rules. In the first clause the leading entry is smaller than
the radius because its enclosing pair already fits.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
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
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

namespace Aux
def zE := E.lit 0
def aE := E.var 16
def bE := E.var 17
def xE := E.var 18
def yE := E.var 19

def first := guardAt consExpr (row 2 consExpr zE aE)
def tail := P.imp (row 2 bE xE yE) (guardAt consExpr (guardAt succExpr
  (guardAt yE (row 2 consExpr succExpr yE))))
def free := P.imp (.lt aE (.var 9)) (guardAt freeExpr (row 3 zE freeExpr zE))
def app := P.imp (row 3 zE aE zE) (guardAt appExpr (row 3 zE appExpr zE))
def nil := guardAt zE (row 4 zE zE zE)
def more := P.imp (row 3 zE aE zE) (.imp (row 4 xE bE zE)
  (guardAt succExpr (guardAt consExpr (row 4 succExpr consExpr zE))))

def checks := P.both first (.both tail (.both free (.both app (.both nil more))))

theorem same : MatrixEval.RejectPath.Unary.extraCheck = Stage.loop4 checks := rfl

private theorem consSafe : avoids 11 consExpr := by
  change True ∧ (16 ≠ (11:Nat) ∧ 17 ≠ (11:Nat))
  decide

private theorem nextSafe : avoids 11 succExpr := by
  change (18 ≠ (11:Nat)) ∧ True
  decide

theorem firstRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f first) (2^232) := by
  refine Fits.pad (F.guard (d:=2^231+2^229) F.cons (by decide) consSafe ?_) (by decide)
  intro v Δ g i c tree small fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  have bound := Tree.firstLess (t:=t) cur.base tree cur.ta cur.radius.numeric small
  exact cur.write (by decide) (by decide) fc zero ⟨cur.ta,bound,show 16 ≠ (11:Nat) by decide⟩

theorem tailRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f tail) (2^232) := by
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229+2^227) F.cons
    (by decide) consSafe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  refine Fits.pad (cur.guard (d:=2^231+2^229+20) cur.next (by decide) nextSafe ?_) (by decide)
  intro w Θ h e s _ _ fs
  have later := cur.map e
  refine later.guard (d:=2^231+2^229) (k:=0) (Compute.reg later.ty)
    (by decide) (show 19 ≠ (11:Nat) by decide) ?_
  intro v' Ξ j k u _ _ fy
  exact (later.map k).write (by decide) (by decide) ((fc.map e).map k) (fs.map k) fy

theorem freeRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f free) (2^232) := by
  have safe : avoids 11 freeExpr := by
    change True ∧ (16 ≠ (11:Nat))
    decide
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229) F.fr (by decide) safe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  exact cur.write (by decide) (by decide) zero fc zero

theorem appRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f app) (2^232) := by
  have safe : avoids 11 appExpr := by
    change True ∧ (16 ≠ (11:Nat) ∧ True)
    decide
  refine Fits.pad (skipPremise _ (F.guard (d:=2^231+2^229) F.app (by decide) safe ?_)) (by decide)
  intro v Δ g i c _ _ fc
  have cur := F.map i
  obtain ⟨_,zero⟩ := cur.empty
  exact cur.write (by decide) (by decide) zero fc zero

theorem nilRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f nil) (2^232) := by
  obtain ⟨_,zero⟩ := F.empty
  exact (skipPremise (.lt zE (.var 14)) (F.write (j:=4) (by decide) (by decide)
    zero zero zero)).pad (by decide)

theorem moreRow (F : ExtraFrame Γ t f L R a b x y) :
    Fits Γ (t.view f more) (2^232) := by
  refine Fits.pad (skipPremise _ (skipPremise _ (F.guard (d:=2^231+2^229+2^227)
    F.next (by decide) nextSafe ?_))) (by decide)
  intro v Δ g i s _ _ fs
  have cur := F.map i
  refine Fits.pad (cur.guard (d:=2^231+2^229) cur.cons (by decide) consSafe ?_) (by decide)
  intro w Θ h e c _ _ fc
  have later := cur.map e
  obtain ⟨_,zero⟩ := later.empty
  exact later.write (by decide) (by decide) (fs.map e) fc zero

theorem allRows : Extra checks := by
  intro n m B Γ t f L R a b x y F
  exact (Stage.both (firstRow F) (Stage.both (tailRow F) (Stage.both (freeRow F)
    (Stage.both (appRow F) (Stage.both (nilRow F) (moreRow F)))))).pad (by decide)
end Aux

theorem auxiliary : ChecksFor MatrixEval.RejectPath.Unary.extraCheck :=
  Aux.same.symm ▸ fromExtra Aux.checks Aux.allRows

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
