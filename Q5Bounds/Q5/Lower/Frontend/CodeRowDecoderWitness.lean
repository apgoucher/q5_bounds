import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmetic

/-! # Choosing the child before quantifying over stacks

The formula code y is the same at every new argument and stack.
It is introduced as an existential witness outside both binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth)
open Strong (Pf pad fit)
open DecoderArithmetic (Build done)
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Source.Forcing.Arithmetic.Test (decoder)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {U D a x y : Fin n}

def onStacks (U D y x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ 0)
      (MP.sat U.succ.succ D.succ.succ y.succ.succ 0))))

theorem onStacksMap (ρ : Fin n → Fin m) (U D y x : Fin n) :
    rename ρ (onStacks U D y x) = onStacks (ρ U) (ρ D) (ρ y) (ρ x) := by
  simp only [onStacks,rename,MP.satMap,Order.renameOrdered]
  rfl

theorem onStacksSize (U D y x : Fin n) : depth (onStacks U D y x) ≤ 500 := by
  simp only [onStacks,MP.satDepth,DecoderLookup.orderedDepth,depth]
  decide +kernel

theorem introduceAll (below : Pf Γ (.mem y a) (2^228))
    (tag : Pf Γ (rename (three D a y) decoder.all) (2^228))
    (body : Pf Γ (onStacks U D y x) d) :
    Pf Γ (allCase U D a x) (max d (2^228)+100) := by
  have b : Build Γ (allCase U D a x) Strong.K (max (max (2^228) (2^228)+24) d+24+12) := by
    change Build Γ (ex (andF (andF (.mem 0 a.succ)
      (rename (three D.succ a.succ 0) decoder.all))
      (onStacks U.succ D.succ 0 x.succ))) _ _
    apply Build.one y
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,onStacksMap]
    exact ((done below).and (done tag)).and (done body)
  exact pad (b (fit ((allCaseSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
