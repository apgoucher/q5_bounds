import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEnumerate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOrigin

/-! # Bounding the literal children at a chosen coordinate

Cut in both the level of the old name and the literal entry before
descending to the child. This keeps the cost of the entry outside the
rank computation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {E x l M : Fin n}

open GraphKit.Orders (inLevelF dep_in)
open Force (get)
open Order.Compose (renOrd)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

theorem Certifies.origin (a : Certifies Γ w Y E x) (Z : Coverage.Region Γ w l M)
    (ord : Pf Γ (ordinalFormula σ) 512) (ix : Pf Γ (inLevelF x σ) (2^200)) :
    Origin Γ w Y E σ := by
  intro m Δ f j p b vp active d go
  refine pad (a j p b vp active (d:=max d (2^246)+6) ?_) (by omega)
  intro r Ξ g i u t graph row
  have h := comp j i
  let P := inLevelF (g (f x)) (g (f σ))
  let Q := entry (g (f x)) u t
  have k := comp (Force.addContext Ξ P) (Force.addContext (P :: Ξ) Q)
  have o := carry (comp h k) ord
  rw [renOrd] at o
  have low := Decide.NameChild.entryRank (x:=g (f x)) (y:=u) (c:=t)
    (d:=512) (e:=0) (r:=0) (Z.map (comp h k)).lo.ground o
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have endStep := go (comp i k) u (Order.extra Q (Order.extra P graph))
    (pad low (by decide))
  have remove := Exclusion.cut (Order.extra P row) (of_decide_eq_true rfl) endStep
  have hi := Order.Compose.Rank.carryIn h ix
  exact pad (Exclusion.cut hi ((dep_in ..).trans (by decide)) remove) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
