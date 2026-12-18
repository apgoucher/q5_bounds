import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowEquality

/-! # The seven tagged matrices as a single ordinary verifier test

The eight free witnesses precede the previous ten slots. Slots 0 and 1
are X and Y, and slot 2 is the implication body in tags 21 and 24.
The original formula and assignment remain in slots 11 and 10.
-/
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
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

namespace Row
open Children (D cap answer lift up bindSlots Solves)
namespace Quantified

def ambient : Fin 6 → Fin 18 := up 8 ∘ placement

def atLine (i : Fin 18) := answer ambient i 10

def atExtension (i : Fin 18) := answer (lift ∘ ambient) (lift i) 0

def allBelow := @allE 18 ambient 10

def someBelow := @someE 18 ambient 10

/-- Indices 0 through 6 stand for the verifier tags 20 through 26. -/
def matrix : Nat → HF.Formula 18
  | 0 => single (atLine 11) (atLine 3) (atLine 1)
    ((atLine 3).imp (allBelow (atExtension 0)))
    (someBelow ((atExtension 0).imp (old (atLine 1))))
  | 1 => double (atLine 11) (atLine 3) (atLine 4) (atLine 5) (atLine 6)
    ((atLine 3).imp (allBelow (atExtension 2)))
    ((atLine 5).imp (allBelow (atExtension 0)))
    ((allBelow (atExtension 1)).imp (atLine 6))
    (allBelow ((atExtension 2).imp ((atExtension 0).imp (atExtension 1))))
  | 2 => single (atLine 11) (atLine 0) (atLine 3)
    ((allBelow (atExtension 1)).imp (atLine 3))
    (allBelow ((old (atLine 0)).imp (atExtension 1)))
  | 3 => single (atLine 11) (atLine 0) (atLine 3)
    ((someBelow (atExtension 1)).imp (atLine 3))
    (someBelow ((old (atLine 0)).imp (atExtension 1)))
  | 4 => double (atLine 11) (atLine 3) (atLine 4) (atLine 5) (atLine 6)
    ((atLine 3).imp (allBelow (atExtension 2)))
    ((atLine 5).imp (someBelow (atExtension 0)))
    (allBelow ((atExtension 2).imp ((atExtension 0).imp (atExtension 1))))
    (allBelow ((atExtension 1).imp (old (atLine 6))))
  | 5 => substTest (atLine 11) (atLine 4) (atLine 5) (atLine 2) (atLine 3)
    (term ambient 10 0 6) (term ambient 10 1 7) (.eq 6 7)
  | 6 => reflTest ambient 11 10 0 6
  | _ => .bot

private theorem atSize (i : Fin 18) : depth (atLine i) ≤ 800 :=
  Children.answerDepth ambient i 10

private theorem bodySize (i : Fin 18) : depth (atExtension i) ≤ 800 :=
  Children.answerDepth (lift ∘ ambient) (lift i) 0

theorem checkedMatrix (k : Nat) (hk : k < 7) :
    Solves ambient 11 10 (matrix k) 950 600 := by
  have indices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (specialize ambient 10 (atSize 11) (atSize 3) (atSize 1) (bodySize 0)).atRow
  · exact (distribute ambient 10 (atSize 11) (atSize 3) (atSize 4) (atSize 5) (atSize 6)
      (bodySize 2) (bodySize 0) (bodySize 1)).atRow
  · exact (vacuous ambient 10 (atSize 11) (atSize 0) (atSize 3) (bodySize 1)).atRow
  · exact (introduce ambient 10 (atSize 11) (atSize 0) (atSize 3) (bodySize 1)).atRow
  · exact (eliminate ambient 10 (atSize 11) (atSize 3) (atSize 4) (atSize 5) (atSize 6)
      (bodySize 2) (bodySize 0) (bodySize 1)).atRow
  · exact (substitute (atSize 11) (atSize 4) (atSize 5) (atSize 2) (atSize 3)
      (termDepth ambient 10 0 6) (termDepth ambient 10 1 7)
      (e:=HF.Formula.eq 6 7) (by decide)).atRow
  · exact reflexivity ambient 11 10 0 6

end Quantified

end Row
end Q5Bounds.Frontend.SetProof
end
