import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollect

/-! # Opening the two raw witnesses in the remaining graph proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open Uniform (inputScope)
open private Local.GraphDomain.size from Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraph

abbrev opened := roster classKey .here :: liftHyps .raw Local.GraphDomain.scope

/-- A is the previous name. E is newest. Its membership and totality
laws occur together in the top hypothesis, and the literal domain
packet is the next one down. -/
def remaining : Prop :=
  Deduction opened (ambient Source.Forcing.Realize.Critical.graph Fin.elim0)
    (2^256) (2^254-18)

private theorem close {P : Form (.raw :: F)} {q : Form F}
    (p : Deduction Γ (P.existsFreeTop Kind.raw) 6000 1629)
    (kp : formulaRank P ≤ 160) (kq : formulaRank q ≤ 3000)
    (u : Deduction (P :: liftHyps .raw Γ) (q.weakenFree Kind.raw) (2^256) (2^254-18)) :
    Deduction Γ q (2^256) (2^254-14) := by
  apply (p.exE (q:=q) u).enlarge _ (by decide)
  omega

theorem withEdges (p : remaining) : Local.GraphDomain.remaining := by
  let goal : Form (.raw :: inputScope) := ambient Source.Forcing.Realize.Critical.graph Fin.elim0
  have h : formulaRank goal ≤ 3000 :=
    (ambientCost Source.Forcing.Realize.Critical.graph Fin.elim0).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 Local.GraphDomain.size) _).trans (by decide))
  refine close (P:=roster classKey .here) (q:=goal) edges (rosterRank ..) h ?_
  unfold goal
  rw [ForcedFinish.Link.Accept.Natural.shift]
  have t : (fun i : Fin 0 => (Fin.elim0 i : Raw (.raw :: inputScope)).weakenFree Kind.raw) =
      Fin.elim0 := funext fun i => i.elim0
  rw [t]
  exact p

theorem addGraph {Ω : List (HF.Formula 1)} (b : Background Ω) (p : remaining) :
    Background (closedAtInput Source.Forcing.Realize.Critical.graph :: Ω) :=
  Local.GraphDomain.addGraph b (withEdges p)

end Q5Bounds.Frontend.SetProof.GraphCollect
end
