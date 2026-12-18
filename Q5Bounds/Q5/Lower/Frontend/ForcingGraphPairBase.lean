import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBase
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairSet

/-! # Literal guarded ordered pairs in the scope of graph collection

Supply Pairing and the two live coordinates to a bounded set proof.
Its conclusion is the guarded existential of the hereditary quotient.
Move that witness to a raw existential, retaining the guard explicitly.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open SetArithmetic (two three)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

open private Pairing.proveIn from Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

theorem ambientPairing (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) :
    Deduction Γ (ambient (PureZFCore.sentence .pairing) Fin.elim0) 6000 600 := by
  have raw : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 (108+d) := by
    cases F <;> exact h.pairs
  have localLaw := Pairing.proveIn (Γ:=RawRelationCodes.unorderedIn F :: Γ)
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (raw.cut localLaw).enlarge
  · have a : formulaRank (RawRelationCodes.unorderedIn F) ≤ 100 := of_decide_eq_true rfl
    have b : formulaRank (ambient (PureZFCore.sentence .pairing)
        (Fin.elim0 : Fin 0 → Raw F)) ≤ 150 :=
      (ambientCost _ _).trans (by decide +kernel)
    rw [formulaRank]
    omega
  · omega

open VonNeumannArithmetic (ordered ex)

private theorem readEx {n : Nat} (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) :
    ambient (ex p) ρ =
      quantified (ambient p (Fin.cases top (fun i => (ρ i).weakenFree Kind.raw))) := rfl

theorem readPair (x y : Idx F) :
    ambient (Order.pairs 0 1) (two (nm x) (nm y)) =
      quantified (orderedAt (up x) (up y) .here) := by
  let ρ := two (nm x) (nm y)
  let τ : Fin 3 → Raw (.raw :: F) := Fin.cases top (fun i => (ρ i).weakenFree Kind.raw)
  let f : Fin 3 → Fin 3 := three 1 2 0
  have eq : ordered (1 : Fin 3) 2 0 = SetArithmetic.rename f (ordered 0 1 2) :=
    (Order.renameOrdered f 0 1 2).symm
  rw [Order.pairs,readEx]
  change quantified (ambient (ordered 1 2 0) τ) = _
  rw [eq,Source.Forcing.Realize.Critical.Local.ambientRename]
  apply congrArg quantified
  apply congrArg (ambient (ordered 0 1 2))
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))

end Q5Bounds.Frontend.SetProof.GraphCollect
end
