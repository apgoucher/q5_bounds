import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

open Decide
open Order.Compose (up)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Symmetry.Image.atLevel from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
open Q5Bounds.Theory (transitiveFormula)

private theorem downwardLevel (a : CheckRank.Frame Γ t U) :
    Goal Γ (transitiveFormula U) (2^101+16) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := HF.Formula.mem 0 (1 : Fin (n+2))
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := Greatest.Permutation.Diagonal.down (x:=1) (y:=0) (a.map (comp i j))
    (carry j (get (u:=P) (d:=0) List.mem_cons_self)) (get (d:=0) List.mem_cons_self)
  exact (done k).imp.all.imp.all.raise (by decide)

private theorem pairedLevel (a : CheckRank.Frame Γ t U)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem x U) 0) (r : Pf Γ (.mem y U) 0) (o : Pf Γ (VonNeumannArithmetic.ordered x y z) 0) :
    Pf Γ (.mem z U) (2^221) := by
  apply pad (d:=max 512 (2^220)+48) _ (by decide)
  refine Atoms.Equation.openOne (e:=2^220) zero (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Δ i h
  exact Symmetry.Image.atLevel (x:=0) (t:=x.succ) (r:=y.succ) (j:=z.succ) (a.map i)
    (Graph.carryPair i pair) h (pad (carry i l) (by decide))
    (pad (carry i r) (by decide)) (pad (carry i o) (by decide))

/-- The very level witness under consideration is transitive and closed
    under VonNeumannArithmetic.ordered pairs, by the two-step rank bound at a regular index. -/
theorem levelClosed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : CheckRank.Frame Γ t U) : Pf Γ (closedF U) (2^222) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have laws := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  let D := ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  let P := HF.Formula.mem 2 U.succ.succ.succ
  let Q := HF.Formula.mem 1 U.succ.succ.succ
  let R := VonNeumannArithmetic.ordered 2 1 (0 : Fin (n+3))
  have i := comp (up Γ) (comp (up _) (up _))
  have j := comp (Force.addContext D P) (comp (Force.addContext _ Q) (Force.addContext _ R))
  have z := pairedLevel (x:=2) (y:=1) (z:=0) (a.map (comp i j))
    (Graph.carryPair (comp i j) laws.pair) (carry (comp i j) (NumberCases.obtainZero laws.nums.seed))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((downwardLevel a).leftRight (done z).imp.imp.imp.all.all.all).raise (by decide)
    (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

