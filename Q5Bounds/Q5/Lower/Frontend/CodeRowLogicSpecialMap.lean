import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropBind

/-! # A common assignment extension for tags 20 and 23

The two original registers are kept in their parsed order. In tag 20
the first register is the body under the quantifier. In tag 23 the
second register is the body. Only that register uses the new stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

def transfer (j : Nat) (U D σ x y τ : Fin n) : HF.Formula n :=
  if j = 20 then .imp (sat U D x τ) (sat U D y σ)
  else .imp (sat U D x σ) (sat U D y τ)

def across (j : Nat) (U D σ x y : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ)
    (ex (andF (ordered 1 σ.succ.succ 0)
      (transfer j U.succ.succ D.succ.succ σ.succ.succ x.succ.succ y.succ.succ 0))))

theorem transferMap (g : Fin n → Fin m) :
    rename g (transfer j U D σ x y τ) =
      transfer j (g U) (g D) (g σ) (g x) (g y) (g τ) := by
  by_cases h : j = 20 <;> simp only [transfer,h,↓reduceIte,rename,satMap]

theorem acrossMap (g : Fin n → Fin m) :
    rename g (across j U D σ x y) =
      across j (g U) (g D) (g σ) (g x) (g y) := by
  simp only [across,Line.rename_ex,Line.rename_and,rename,Order.renameOrdered,transferMap]
  rfl

theorem acrossSize (j : Nat) (U D σ x y : Fin n) : depth (across j U D σ x y) ≤ 1000 := by
  by_cases h : j = 20 <;>
    simp only [across,transfer,h,↓reduceIte,depth_and,depth_ex,DecoderLookup.orderedDepth,
      depth,satDepth] <;> decide

theorem extend (head : Pf Γ (.mem v U) 0) (pair : Pf Γ (ordered v σ τ) 24)
    (step : Pf Γ (transfer j U D σ x y τ) (2^233)) :
    Pf Γ (across j U D σ x y) (2^233 + 72) := by
  have z : Build Γ (across j U D σ x y) Strong.K (2^233+72) := by
    unfold across
    apply Build.one v
    rw [Line.rename_and,rename,Line.rename_ex,Line.rename_and,
      Order.renameOrdered,transferMap]
    refine (done head).and ?_
    apply Build.one τ
    rw [Line.rename_and,Order.renameOrdered,transferMap]
    exact (done pair).and (done step)
  exact z (fit ((acrossSize ..).trans (by decide)))

open Quantified (ambient atLine atExtension someBelow)
open Distribution (lineAt allAt)

theorem someAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (someBelow (atExtension i)) =
      Gate.atSomeStack (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Children.answer,Line.rename_ex,Line.rename_and,rename,MP.satMap,MP.satAt,
    Order.renameOrdered]
  rfl

theorem leftAt (ρ : Fin 18 → Fin n) :
    rename ρ (someBelow ((atExtension 0).imp (Quantified.old (atLine 1)))) =
      across 20 (ρ (ambient 2)) (ρ (ambient 3)) (ρ 10) (ρ 0) (ρ 1) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Quantified.old,atLine,Children.answer,Line.rename_ex,Line.rename_and,
    rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

theorem rightAt (ρ : Fin 18 → Fin n) :
    rename ρ (someBelow ((Quantified.old (atLine 0)).imp (atExtension 1))) =
      across 23 (ρ (ambient 2)) (ρ (ambient 3)) (ρ 10) (ρ 0) (ρ 1) := by
  simp only [someBelow,Quantified.someE,Quantified.existsIn,Children.member,Children.more,
    atExtension,Quantified.old,atLine,Children.answer,Line.rename_ex,Line.rename_and,
    rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

def witnesses (f : Fin 17 → Fin n) (x y l : Fin n) :=
  Distribution.witnesses f x y x l x x x

theorem inherited (f : Fin 17 → Fin n) (x y l : Fin n) :
    witnesses f x y l ∘ up 8 = f ∘ up 7 := by funext i; rfl

def test (j : Nat) (U D σ a x y l : Fin n) :=
  if j = 20 then Quantified.single (sat U D a σ) (sat U D l σ) (sat U D y σ)
    ((sat U D l σ).imp (onStacks U D x σ)) (across j U D σ x y)
  else Quantified.single (sat U D a σ) (sat U D x σ) (sat U D l σ)
    ((Gate.atSomeStack U D y σ).imp (sat U D l σ)) (across j U D σ x y)

theorem leftMatrix (f : Fin 17 → Fin n) (x y l : Fin n) :
    rename (witnesses f x y l) (Quantified.matrix 0) =
      test 20 (f (site 2)) (f (site 3)) (f 9) (f 10) x y l := by
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,allAt,leftAt]
  rfl

theorem rightMatrix (f : Fin 17 → Fin n) (x y l : Fin n) :
    rename (witnesses f x y l) (Quantified.matrix 3) =
      test 23 (f (site 2)) (f (site 3)) (f 9) (f 10) x y l := by
  rw [Quantified.matrix,Quantified.single]
  simp only [Line.rename_and,rename,lineAt,someAt,rightAt]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
