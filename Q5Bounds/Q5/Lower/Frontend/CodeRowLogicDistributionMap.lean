import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUnder

/-! # Interpreting the distribution matrix at the chosen witnesses

Slots 0 through 2 hold the two operands and the implication under
the quantifier. Slots 3 through 6 hold the two outer operands and
the two universals on the right. Slot 7 is unused.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Propositional (law combine)
variable {n d k : Nat} {Γ : List (HF.Formula n)} {X Y Z W U D x y t z a b c σ : Fin n}
    {p q : Pattern}

open Source.Forcing (Decoder)
open Quantified (ambient atLine atExtension allBelow)
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Distribution

def witnesses (f : Fin 17 → Fin n) (x y i l r b c : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases i (Fin.cases l (Fin.cases r (Fin.cases b
    (Fin.cases c (Fin.cases x (f ∘ Children.up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x y i l r b c : Fin n) :
    witnesses f x y i l r b c ∘ Children.up 8 = f ∘ Children.up 7 := by
  funext j
  rfl

theorem lineAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (atLine i) = sat (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  rw [atLine,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]

theorem allAt (ρ : Fin 18 → Fin n) (i : Fin 18) :
    rename ρ (allBelow (atExtension i)) =
      onStacks (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ 10) := by
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

theorem underImp (ρ : Fin 18 → Fin n) (i j k : Fin 18) :
    rename ρ (allBelow ((atExtension i).imp ((atExtension j).imp (atExtension k)))) =
      Gate.allImp (ρ (ambient 2)) (ρ (ambient 3)) (ρ i) (ρ j) (ρ k) (ρ 10) := by
  simp only [allBelow,Quantified.allE,Quantified.every,Children.member,Children.more,
    atExtension,Children.answer,rename,MP.satMap,MP.satAt,Order.renameOrdered]
  rfl

def test (U D σ a x y i l r b c : Fin n) :=
  Quantified.double (sat U D a σ) (sat U D l σ) (sat U D r σ) (sat U D b σ) (sat U D c σ)
    ((sat U D l σ).imp (onStacks U D i σ))
    ((sat U D b σ).imp (onStacks U D x σ))
    ((onStacks U D y σ).imp (sat U D c σ))
    (Gate.allImp U D i x y σ)

theorem matrixMap (f : Fin 17 → Fin n) (x y i l r b c : Fin n) :
    rename (witnesses f x y i l r b c) (Quantified.matrix 1) =
      test (f (Recognize.site 2)) (f (Recognize.site 3)) (f 9) (f 10) x y i l r b c := by
  rw [Quantified.matrix,Quantified.double]
  simp only [Line.rename_and,rename,lineAt,allAt,underImp]
  rfl

end Distribution

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
