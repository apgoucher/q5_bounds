import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLevels
import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrder
import Q5Bounds.Q5.Lower.Frontend.CodeMappedActive
import Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanBase

/-! # Deriving the condition and name laws from the condition action

The same pair of graph witnesses is used for all the laws. Functionality,
reversal and totality at all smaller levels are available after the cuts.
-/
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

open Greatest.Permutation.Mapped (cleanAx keepsNames)

def RunAction (Γ : List (HF.Formula n)) (b F : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 1000 →
    (∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Greatest.Permutation.Carrier.Action Δ b F → Pf Δ Q (35*T+307)) → Pf Γ Q (35*T+310)

theorem verifyAction (data : FamilySite.Data Γ w W κ U b M)
    (ord : Order.Frame Γ b w.carrier w.order) (pair : Order.pairLaw n ∈ Γ)
    (un : Atoms.Equation.Unions Γ) (ind : Order.closed n cleanAx ∈ Γ)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (localProof : Swaps (scope Γ b F H) S →
      RunAction (scope Γ b F H) b F ∧ MeetImage (scope Γ b F H) w F p t) :
    VerifyAt (allLevels F b :: Γ) w p t S F H := by
  intro sw Q size body
  let Θ := scope Γ b F H
  have fromΓ := enterScope Γ b F H
  have j : Force.extend id (allLevels F b :: Γ) Θ :=
    Atoms.EqLogic.keep fun _ k => .tail _ (.tail _ (.tail _ (.tail _ k)))
  obtain ⟨run, m⟩ := localProof (sw.map j)
  refine run size ?_
  intro Δ f k
  let i := comp fromΓ f
  have d := data.map i
  have o := ord.map i
  have pairs := Graph.carryPair i pair
  have u := carryGraph i a
  have v := carryGraph i h
  have r : Pf Θ (symmetric F) 0 := get (.tail _ List.mem_cons_self)
  have s : Pf Θ (symmetric H) 0 := get List.mem_cons_self
  have z : Pf Θ (functional H) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have r' : Pf Δ (symmetric F) 0 := carry f r
  have s' : Pf Δ (symmetric H) 0 := carry f s
  have z' : Pf Δ (functional H) 0 := carry f z
  have c : Keeps Δ F w.carrier := Greatest.Permutation.Carrier.conditions k d.high u o
  have l : Keeps Δ H w.names := keepsNames (w:=w) d pairs (un.map i) v s' r' k o u (DecoderArithmetic.Values.closedMap i ind)
  have e := edges (w:=w) d.high o pairs u k
  exact body f ⟨c,l,e,Greatest.Permutation.Mapped.preserves (A:=w) d.high.ground.equality c e z' v,fun j => m (comp f j)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
