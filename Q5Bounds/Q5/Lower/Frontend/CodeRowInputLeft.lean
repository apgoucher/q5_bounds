import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
import Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

/-! # The row packet from the parser's arithmetic

The same thirteen closed tests can be used at either arity. On the row
the initial inductive set is derived from the book. The remaining
arithmetic deduction is the successor equation in the left factor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open DecoderArithmetic
open GraphKit (depth depth_rename)
open Recognize (packet whereAt)
open private liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

variable {n : Nat} {Ξ : List (HF.Formula 5)} {Ω Λ : List (HF.Formula 1)}

def sentences : List (HF.Formula 0) :=
  [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF,
    PureZFCore.sentence .pairing, AddAdvance.noCycle, AddAdvance.patchF,
    Values.sep (Values.pred symbols.add), Values.sep (Values.pred symbols.mul),
    Values.sep (Unpair.before 1 0), Values.sep (Unpair.after 1 0), Unpair.separation]

def arithmetic (n : Nat) := sentences.map (Order.closed n)

theorem arithmeticDepth (n : Nat) : ∀ p ∈ arithmetic n, depth p ≤ 2^246 := by
  intro p i
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
  rw [Order.closed,depth_rename]
  have h : ∀ z ∈ sentences, depth z ≤ 2^246 := by
    simp only [sentences,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    decide +kernel
  exact h _ j

theorem rowData (i : ∀ p ∈ arithmetic 5, p ∈ Ξ) :
    AddSeed.Env Ξ ∧ Order.closed 5 Unpair.separation ∈ Ξ ∧
    Values.Data (augmented Ξ) ∧ Unpair.Comparisons (augmented Ξ) := by
  simp only [arithmetic,sentences,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at i
  obtain ⟨r,s,t,m,e,p,b,u,a,q,x,y,j⟩ := i
  have E : AddSeed.Env Ξ := ⟨⟨r,s,t,m⟩,e,p⟩
  have B : AddAdvance.Basis Ξ := ⟨E,b,u⟩
  exact ⟨E,j,⟨B.push _,List.mem_cons_self,.tail _ a,.tail _ q⟩,⟨.tail _ x,.tail _ y⟩⟩

theorem fromLeft (i : ∀ p ∈ arithmetic 5, p ∈ Ξ) (L : Unpair.Left (augmented Ξ)) :
    Children.D (opened Ξ) packet Recognize.budget ∧
    Children.D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    Children.D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget := by
  obtain ⟨E,j,A,C⟩ := rowData i
  exact fromStep E j (Unpair.next A C L)

end Q5Bounds.Frontend.SetProof.Row.Input
end
