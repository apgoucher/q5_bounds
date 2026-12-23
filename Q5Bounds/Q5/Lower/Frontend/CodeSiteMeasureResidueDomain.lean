import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionOver

/-! # The inclusion needed at the seed

The reverse half of the domain equation suffices. This direction
requires upward preservation of the order type, so the witnessing
bijection may stay in the old name domain throughout the transfer.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upGuard guardMem upMem downMem upAnd downAll downImp)

theorem upSubset (x y : Fin n) : Up (subset x y) (33*T) :=
  Up.raise (upGuard (guardMem x) (downMem 0 x.succ) (upMem 0 y.succ)
    (of_decide_eq_true rfl)) (by decide)

def OrderUp : Prop := Up (orderType (0 : Fin 4) 2) (150*T)

theorem downReceives (ord : OrderUp) : Down (receives (0 : Fin 3) 1 2) (151*T) :=
  Down.raise (Collection.Cross.downAll (downImp (upAnd (upSubset (0 : Fin 4) 3) ord
    (by decide +kernel)) (downMem 0 1) (by decide +kernel)) (by decide +kernel)) (by decide)

open Measure (Pr take specialize)

private theorem intoDomain : Pr [domain (0 : Fin 3) 1 2] (receives 0 1 2) 64 := by
  let Ξ := [domain (0 : Fin 3) 1 2].map (rename Fin.succ)
  have h : Pr Ξ (domain 1 2 3) 0 := take List.mem_cons_self
  have z : Pr Ξ (both (.mem 0 1) (andF (subset 0 3) (orderType 0 2))) 2 :=
    specialize h 0 (by decide +kernel)
  exact (z.right (by decide +kernel)).allI.enlarge (by decide +kernel) (by decide)

theorem Frame.receivesAt (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 4) (ρ 1) (ρ 2)) (receives 0 1 2)) (52*T) := by
  let σ := three (ρ 4) (ρ 1) (ρ 2)
  have h := c.domainLaw
  rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at h
  have r : Bundle.Ready Γ (targetSite α) (α 13) σ [domain 0 1 2] (51*T+3680) := by
    refine ⟨⟨fun q hq => ?_⟩,c.ready.live,?_⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact h
    · exact Fin.cases (c.ready.names 4) (Fin.cases (c.ready.names 1)
        (Fin.cases (c.ready.names 2) fun i => i.elim0))
  exact pad (r.force intoDomain le_rfl (by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    decide +kernel) (Listing.basis c.head.origin).order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
