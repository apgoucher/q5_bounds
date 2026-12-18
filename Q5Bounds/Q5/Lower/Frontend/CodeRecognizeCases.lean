import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeMap
import Q5Bounds.Q5.Lower.Frontend.CodeRecognizePacket

/-! # Injecting the three reconstructed branches into the original row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def move (p : HF.Formula 10) : HF.Formula 17 := rename (up 7) p
def mpCase := Children.appCase placement 3 2
def genCase := Children.genCase placement 3 2
def shiftCase := Children.shiftCase placement 3 2
end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
