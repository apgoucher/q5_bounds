import Q5Bounds.Q5.Lower.Frontend.CodeRowTester
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # A uniform comparison law for later uses at arbitrary table codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Prepared (telescope shiftSlots telescopeDepth)
open MatrixEval (P)
open GraphKit (depth depth_and)
open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace TestLaw
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

def fields (p : P) (f : Fin 17 → Fin n) (z L Z l D M : Fin n) :=
  andF (number L) (andF (.mem (f 12) L) (andF (.mem (f 11) L)
    (andF (.mem (f 6) L) (andF (.mem (f 5) L) (andF (.mem (f 4) L)
      (andF (.mem z L) ((bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)).imp .bot)))))))

def statement (p : P) (f : Fin 17 → Fin n) (z : Fin n) :=
  telescope n 5 (fields p (shiftSlots n 5 ∘ f) (shiftSlots n 5 z) 4 3 2 1 0)

def law (p : P) (f : Fin 17 → Fin n) :=
  HF.Formula.all ((number 0).imp (statement p (Fin.succ ∘ f) 0))

theorem fieldsMap (g : Fin n → Fin m) :
    rename g (fields p f z L Z l D M) =
      fields p (g ∘ f) (g z) (g L) (g Z) (g l) (g D) (g M) := by
  simp only [fields,Line.rename_and,Line.rename_number,rename,badMap,Function.comp_apply]

theorem statementMap (g : Fin n → Fin m) :
    rename g (statement p f z) = statement p (g ∘ f) (g z) := by
  unfold statement
  simp only [telescope,Line.rename_ex,fieldsMap]
  rfl

theorem lawMap (g : Fin n → Fin m) :
    rename g (law p f) = law p (g ∘ f) := by
  rw [law,rename,rename,Line.rename_number,statementMap]
  rfl

theorem fieldsDepth (loc : Trail.Local p) :
    depth (fields p f z L Z l D M) ≤ 2^100 := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) ≤
      1000 + 400 * Line.ScreenDepth.cost p :=
    b.bound (pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)) p
  have u : depth (number L) ≤ 1000 := of_decide_eq_true rfl
  unfold Trail.Local at loc
  simp only [fields,depth_and,depth]
  omega

theorem statementDepth (loc : Trail.Local p) : depth (statement p f z) ≤ 2^101 := by
  rw [statement,telescopeDepth]
  have h := fieldsDepth (f:=shiftSlots n 5 ∘ f) (z:=shiftSlots n 5 z)
    (L:=4) (Z:=3) (l:=2) (D:=1) (M:=0) loc
  omega

theorem lawDepth (loc : Trail.Local p) : depth (law p f) ≤ 2^102 := by
  have h := statementDepth (f:=Fin.succ ∘ f) (z:=0) loc
  have u : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
  rw [law,depth,depth]
  omega

end TestLaw
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
