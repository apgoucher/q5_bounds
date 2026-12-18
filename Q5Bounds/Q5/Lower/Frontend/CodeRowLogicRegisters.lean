import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportNegative

/-! # Carrying the four pattern operands through the graph reader

The comparison binds its left result before opening the right graph.
Thus the slots at which the pattern starts include one extra value
beyond the four witnesses. All later renamings preserve the graph's
depth and carry its actual output address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (E Arg)
open MatrixEval.Limited (wks)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf carry)
open Trail (Stage)
open SetArithmetic (Slots rename)
open GraphKit (depth depth_rename)
open Item1SchemaChallenge (sig)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m n' d : Nat} {B : SortContext sig}

namespace Unread.Output

variable {s : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B}
  {a : E} {z : Fin n} {g : Fin n → Fin n'}
  {Γ : List (HF.Formula n)} {Δ : List (HF.Formula n')}

theorem mapped (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (a : E) (z : Fin n) (g : Fin n → Fin n') :
    rename g (Output s f ρ a z) = Output s (g ∘ f) ρ a (g z) := by
  unfold Output Calc.test
  rw [Line.rename_comp,show g ∘ Fin.cases z f = Fin.cases (g z) (g ∘ f)
    from funext (Fin.cases rfl fun _ => rfl)]

theorem map (h : Pf Γ (Output s f ρ a z) 0) (e : Force.extend g Γ Δ) :
    Pf Δ (Output s (g ∘ f) ρ a (g z)) 0 := by
  rw [← mapped]
  exact carry e h

theorem size (sm : depth (Output s f ρ a z) ≤ d) (g : Fin n → Fin n') :
    depth (Output s (g ∘ f) ρ a (g z)) ≤ d := by
  rw [← mapped,depth_rename]
  exact sm

end Unread.Output

namespace Logic
open Unread (Reg Output)

theorem patternOutput (s : Stage B m) (f : Fin m → Fin n) (p : Pattern)
    (x y z w b r : Fin n) :
    patternGraph s f p x y z w b r =
      Output (patternStage s).slots.bind (Fin.cases b (bindFour f x y z w))
        (wks (patternStage s).reg) (p.read (E.var 11) (.var 12) (.var 13) (.var 14)) r := rfl

theorem patternRegisters (s : Stage B m) (f : Fin m → Fin n) (x y z w b : Fin n) :
    let S := (patternStage s).slots.bind
    let F := Fin.cases b (bindFour f x y z w)
    let R := wks (patternStage s).reg
    Reg S F R 11 x ∧ Reg S F R 12 y ∧ Reg S F R 13 z ∧ Reg S F R 14 w :=
  ⟨⟨.there (.there (.there (.there .here))),rfl,rfl⟩,
    ⟨.there (.there (.there .here)),rfl,rfl⟩,
    ⟨.there (.there .here),rfl,rfl⟩,
    ⟨.there .here,rfl,rfl⟩⟩

end Logic
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
