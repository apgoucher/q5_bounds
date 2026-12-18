import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRow
import Q5Bounds.Q5.Lower.Frontend.CodeRowRejectPremises

/-! # Reusing the quotient of a marked address

The reach test stores a product m*q=a with m a successor.
The bounded search writes the factors in the opposite order
and restricts q to a segment ending above the successor of a.
Use the old quotient for both tests. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed
open SetArithmetic (rename)
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

def arithmeticLaws := Commutative.separation :: Difference.separation :: exchangeLaws

/-- The eight-slot argument needs the seed from the book as well as
all the closed laws. Their renamings do not depend on a numerical slot. -/
theorem data : Commutative.Facts (premises arithmeticLaws) := by
  have v := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro u i
  change u ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at i
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp i
  rw [Input.liftClosed]
  apply List.mem_append_right
  change _ ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 8)
  exact List.mem_map_of_mem k

variable {n : Nat} {Γ : List (HF.Formula n)} {m q a u b L : Fin n}

theorem quotient (F : Commutative.Facts Γ) (nu : Pf Γ (number u) 512)
    (nm : Pf Γ (number m) 512) (nq : Pf Γ (number q) 512)
    (nb : Pf Γ (number b) 512) (nl : Pf Γ (number L) 512)
    (sm : Pf Γ (successor u m) 48) (sa : Pf Γ (successor a b) 48)
    (bl : Pf Γ (.mem b L) 48) (p : Pf Γ (prodF m q a) 48) :
    Pf Γ (prodF q m a) (2^220) ∧ Pf Γ (.mem q L) (2^221) := by
  have k := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference nq nu sm p
  have e := ap (AddAdvance.successorTest (pad sa (by decide)) q).2 k
  have i := Force.addContext Γ (HF.Formula.mem q b)
  have d := Difference.trans (x:=q) (F.data.map i) (Values.closedMap i F.difference)
    (extra _ nb) (extra _ nl) (get List.mem_cons_self) (extra _ bl)
  exact ⟨Commutative.mul F.data F.compare F.left F.addInd F.ind nm nq p,
    pad (d.inlineProof e) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
