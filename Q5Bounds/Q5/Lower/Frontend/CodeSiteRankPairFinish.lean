import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairWitness

/-! # Pairing in the chosen rank at every extension of the initial condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairIntro
open private targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

private theorem pairSlots (x y U : Fin n) (f : Fin n → Fin m) :
    f ∘ Fin.cases y (two x U) = Fin.cases (f y) (two (f x) (f U)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))

attribute [local irreducible] Force.tr memAt eqAt

theorem pairsExist (Ω : List (HF.Formula 1)) : PairExists Ω := by
  intro n Γ α e U W M u p x y vp hx hy
  unfold Core.inside
  refine pad (Decide.belowI (d:=2^248+2^247+3000) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [botAt]
  rw [targetMap] at vt tp no
  rw [pairSlots] at no
  refine withRepresentatives (comp e i) (u.map i) (carryValid i vp) vt tp
    (Foundation.carryMem i hx) (Foundation.carryMem i hy) ?_
  intro l Ξ g j q a b z vq qt xa yb rows low
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  have D := basis e'
  have law := PairRows.law D u'.data.low.ground.equality rows vq xa yb (g (f U))
  have r := Force.carryTr j no
  rw [targetMap,pairSlots] at r
  have b := usePair D r vq qt low.live (u'.force e' low vq) law
  exact pad b (by decide)

theorem pairing (Ω : List (HF.Formula 1)) :
    Short Ω (closedAt (PureZFCore.sentence .pairing)) :=
  pairingOf (pairsExist Ω)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
