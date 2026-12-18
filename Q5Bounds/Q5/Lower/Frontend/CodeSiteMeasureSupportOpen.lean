import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportChosen

/-! # Forcing the support assertion for every short map -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
open Measure.Seed.Support.Pick (args argsMap)

private theorem challenge (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g) :
    Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) (denial.imp .bot)) (320*T+30) := by
  refine Decide.belowI (d:=320*T+20) (by decide +kernel) ?_
  intro m Δ f i r vr rq no
  rw [Union.botAt]
  rw [slotsMap] at no
  refine pad ((giv.map i).below (d:=320*T) (c.map i).frame vr (pad rq (by decide)) ?_) (by decide)
  intro Ξ e _ h
  exact atMap derive paid tfr (c.map (comp i e)) h (carryTr e no)

theorem fromProof (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) :
    Required ps (Measure.Seed.Support.test 1 3 4 5 6) := by
  intro n Γ α W M L H t ρ j S u c
  change Pf Γ (tr _ _ ρ (.all (.imp (.mem 0 2)
    (.all (.imp (mapOn 0 1 5) (goal 6 1 0 7 8)))))) _
  refine pad (Decide.forallI (d:=320*T+56) (by decide +kernel) ?_) (by decide)
  intro m Δ f e δ nd
  refine Decide.belowI (d:=320*T+46) (by decide +kernel) ?_
  intro l Ξ k v q vq qp low
  refine Decide.forallI (d:=320*T+40) (by decide +kernel) ?_
  intro z Λ r b g ng
  refine Decide.belowI (d:=320*T+30) (by decide +kernel) ?_
  intro a Θ w o s vs sq law
  let vo := comp b o
  let all := comp (comp e v) vo
  let now := c.map all
  have A := Listing.basis now.frame.head.origin
  have root := Collection.nextEdge A (carryValid vo vq) vs now.frame.ready.live sq (carryEdge vo qp)
  have mem := Force.down A.order (by decide) (pad (carryValid vo vq) (by decide))
    (pad vs (by decide)) (pad sq (by decide)) (carryTr vo low)
  rw [Listing.atomicAt] at mem
  rw [show mapOn (0 : Fin 9) 1 5 = rename (three 0 1 5) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at law
  have h : Given Θ ((w ∘ r ∘ k ∘ f) ∘ α) ((w ∘ r ∘ k ∘ f) ∘ ρ) s (w (r (k δ))) (w g) :=
    ⟨vs,root,carry (comp v vo) nd,carry o ng,pad mem (by decide),pad law (by decide)⟩
  rw [show goal (6 : Fin 9) 1 0 7 8 = rename (slots 6 1 0 7 8) (denial.imp .bot) from rfl,
    Force.trRename,slotsMap]
  exact challenge derive paid tfr now h

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
