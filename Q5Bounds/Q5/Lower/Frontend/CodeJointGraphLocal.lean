import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphAction
import Q5Bounds.Q5.Lower.Frontend.CodeMixedMeet
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMove
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRanks

/-! # One high-level offset serves both graphs and the common refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation.Mapped (cleanAx)
open Greatest.Permutation.Mixed (Copies moves meetOfMoves)
open Greatest.Permutation.Carrier (Data)

def LocalTests (Γ : List (HF.Formula n)) (b c M p t S F H : Fin n) : Prop :=
  let Θ := scope Γ b F H
  Data Θ b M F S → Copies Θ b c p t ∧ RunAction Θ b F

theorem useLocal (d : FamilySite.Data Γ w W κ U b M)
    (o : Order.Frame Γ b w.carrier w.order) (pair : Order.pairLaw n ∈ Γ)
    (un : Atoms.Equation.Unions Γ) (ind : Order.closed n cleanAx ∈ Γ)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (info : Order.Compose.Joint.Ordinals.Inputs Γ) (ext : Ext Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (cut : LowTag.Cut Γ p c L r) (tr : Pf Γ (Force.edge w t r) 512)
    (fix : Pf Γ (fixes F L) (2^224)) (irr : Order.closed n noSelf ∈ Γ)
    (table : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (k : LocalTests Γ b c M p t S F H) : VerifyAt (allLevels F b :: Γ) w p t S F H := by
  refine verifyAction d o pair un ind a h ?_
  intro sw
  let Θ := scope Γ b F H
  let j := enterScope Γ b F H
  have fn : Pf Θ (functional F) 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have levels : Pf Θ (allLevels F b) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have rev : Pf Θ (symmetric F) 0 := get (.tail _ List.mem_cons_self)
  have high := (d.map j).high
  have ords := info.map j
  have exts := ext.map j
  have pairs := Graph.carryPair j pair
  have g := carryGraph j a
  have frame : Data Θ b M F S := ⟨high,ords,exts,pairs,sw,g,fn,rev,levels⟩
  obtain ⟨cp,run⟩ := k frame
  have tb : Pf Θ (defines S M b c p t) 0 := Order.extra _ (Order.extra _
    (Order.extra _ (Order.extra _ (Order.extra _ table))))
  have disp : Greatest.Permutation.Mixed.Moves Θ S b c p t := moves frame.high pairs (carry j e) tb cp
  exact ⟨run, meetOfMoves (W:=w) (DecoderArithmetic.Values.closedMap j law) high.reg ords (o.map j) pairs (un.map j)
    (Force.carryEdge j tr) (cut.map j) exts (carry j fix) fn tb (DecoderArithmetic.Values.closedMap j irr) disp g rev⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
