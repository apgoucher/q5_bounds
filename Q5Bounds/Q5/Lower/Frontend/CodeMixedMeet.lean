import Q5Bounds.Q5.Lower.Frontend.CodeMixedUnion
import Q5Bounds.Q5.Lower.Frontend.CodeMixedRows
/-! # The full compatibility requirement from displacement of used indices. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf carry)
open GraphKit.Orders (regularF)
variable {n : Nat} {Γ : List (HF.Formula n)}
    {F S L M b p c r t : Fin n}

open Atoms.Equation (Unions)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (MeetImage fixes)
variable {W : Force.Site n}

theorem meetOfMoves (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (k : Cut Γ p c L r) (ext : Ext Γ)
    (fix : Pf Γ (fixes F L) (2^224)) (fn : Pf Γ (functional F) 0)
    (table : Pf Γ (Table.defines S M b c p t) 0)
    (irr : Order.closed n Table.noSelf ∈ Γ) (move : Moves Γ S b c p t)
    (h : Pf Γ (graph .condition F M S) 0) (rev : Pf Γ (Reverse.symmetric F) 0) :
    MeetImage Γ W F p t := by
  refine meet (W:=W) (F:=F) (p:=p) law reg data o pairs un tr ?_
  intro m Δ f j q pq v
  have z := carry j table
  rw [Table.renDefines] at z
  intro u Ξ g i
  exact stays (F:=f F) (k.map j) (ext.map j) (carry j fix) (carry j fn)
    z (j _ irr) (move.map j) (carryGraph j h) (carry j rev) pq
    (Carrier.rawOfValid (o.map j) v) i

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
