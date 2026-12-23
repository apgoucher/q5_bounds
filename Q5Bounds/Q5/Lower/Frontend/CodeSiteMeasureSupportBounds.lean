import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphMatch

/-! # Both bounds under a common forced map hypothesis -/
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
open Q5Bounds.Theory (transitiveFormula)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
open private Checked.Card.above from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

private def supportArgs (g δ i a : Fin n) (t : Fin 6 → Fin n) (ρ : Fin 7 → Fin n) : Fin 17 → Fin n :=
  Fin.cases g (Fin.cases δ (Fin.cases i (Fin.cases a
    (Fin.cases (t 0) (Fin.cases (t 1) (Fin.cases (t 2) (Fin.cases (t 3)
    (Fin.cases (t 4) (Fin.cases (t 5) ρ)))))))))

private theorem transitive (c : Frame ps Γ α W M L H t ρ j) (g δ i a q : Fin n) :
    Pf Γ (tr (targetSite α) q (supportArgs g δ i a t ρ) (transitiveFormula 4)) (52*T) := by
  let P := HF.Formula.mem (α 8) (α 9)
  have e := Force.addContext Γ P
  have o := Order.Compose.ordOfReg c.head.high.data.low.reg
  have l := Order.Compose.ordinalDown (Order.extra P o)
    (t:=α 8) (get (d:=0) List.mem_cons_self)
  have z := Checked.Card.transitiveAt (p:=q) (supportArgs g δ i a t ρ) 4
    (comp c.head.origin e) (c.head.un.map e)
    (pad (Order.extra P c.head.right.live) (by decide))
    (pad (Order.extra P c.head.cl) (by decide)) (pad l (by decide))
  exact pad (z.inlineProof (Checked.Card.above c.head.origin c.head.un)) (by decide)

structure Given (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) (q δ g : Fin n) : Prop where
  live : Pf Γ (Force.valid (targetSite α) q) 512
  pin : Pf Γ (edge (targetSite α) q (α 13)) (T+5)
  index : Pf Γ (named (targetSite α) δ) 512
  graph : Pf Γ (named (targetSite α) g) 512
  low : Pf Γ (memAt (targetSite α) q δ (ρ 1)) (10*T)
  law : Pf Γ (tr (targetSite α) q (three g δ (ρ 3)) (mapOn 0 1 2)) (10*T)

theorem Given.map (h : Given Γ α ρ q δ g) (e : Force.extend f Γ Δ) :
    Given Δ (f ∘ α) (f ∘ ρ) (f q) (f δ) (f g) := by
  have t := carryTr e h.law
  rw [SetArithmetic.three_map] at t
  exact ⟨carryValid e h.live,carryEdge e h.pin,carry e h.index,carry e h.graph,
    Foundation.carryMem e h.low,t⟩

private theorem context (c : Frame ps Γ α W M L H t ρ j) (h : Given Γ α ρ q δ g)
    (ni : Pf Γ (named (targetSite α) i) 512) (na : Pf Γ (named (targetSite α) a) 512) :
    Bundle.Ready Γ (targetSite α) q (supportArgs g δ i a t ρ) tests (52*T) := by
  have A := Listing.basis c.head.origin
  have v := pad h.live (show 512 ≤ T by decide)
  have pw (b : Fin 5) : Pf Γ (tr (targetSite α) q (three (t b.succ) (t b.castSucc) g)
      Power.claim) (52*T) :=
    pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin (c.law b g)) (by decide +kernel)
  have live (b : Fin 6) := pad (c.head.chain.inside b).live (show _ ≤ T by decide)
  refine ⟨⟨fun P hp => ?_⟩,v,Fin.cases (pad h.graph (by decide)) (Fin.cases (pad h.index (by decide))
    (Fin.cases (pad ni (by decide)) (Fin.cases (pad na (by decide))
    (Fin.cases (live 0) (Fin.cases (live 1) (Fin.cases (live 2)
    (Fin.cases (live 3) (Fin.cases (live 4) (Fin.cases (live 5) c.ready.names)))))))))⟩
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show mapOn (0 : Fin 17) 1 13 = rename (three 0 1 13) (mapOn 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad h.law (by decide)
  · rw [Listing.atomicAt]
    exact pad h.low (by decide)
  · have z := Force.down A.order (by decide +kernel) c.ready.live v h.pin c.edge
    rw [Listing.atomicAt] at z ⊢
    change Pf Γ (memAt _ _ (ρ 1) (t 0)) _
    rw [c.slot]
    exact pad z (by decide)
  · exact transitive c g δ i a q
  · let f : Fin 7 → Fin 17 := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    rw [show defines (13 : Fin 17) 14 15 16 = rename f (defines 3 4 5 6) from rfl,Force.trRename]
    have idx : supportArgs g δ i a t ρ ∘ f = ρ := funext fun _ => rfl
    rw [idx]
    exact pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin c.measureLaw)
      (by decide +kernel)
  · rw [Force.trRename,SetArithmetic.two_map]
    exact pad (Force.down A.order (by decide +kernel) c.ready.live v h.pin c.domainCover)
      (by decide +kernel)
  · rw [show Nested.pw (4 : Fin 17) 5 = rename (three 5 4 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 0
  · rw [show Nested.pw (5 : Fin 17) 6 = rename (three 6 5 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 1
  · rw [show Nested.pw (6 : Fin 17) 7 = rename (three 7 6 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 2
  · rw [show Nested.pw (7 : Fin 17) 8 = rename (three 8 7 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 3
  · rw [show Nested.pw (8 : Fin 17) 9 = rename (three 9 8 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pw 4
  · exact pad (closedAt (ForcedUnique.refl A v)) (by decide)
  · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)

theorem Given.outputs (h : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (memAt (targetSite α) q g (t 5)) (55*T) ∧
    Pf Γ (tr (targetSite α) q (three g δ g) (indexed 0 1)) (55*T) ∧
    Pf Γ (tr (targetSite α) q (three g g g) (functional 0)) (55*T) := by
  have b := context c h h.graph h.graph
  have A := Listing.basis c.head.origin
  have m := b.force graphIn le_rfl sizes A.order (by decide)
  have e := b.force indices le_rfl sizes A.order (by decide)
  have k := b.force function le_rfl sizes A.order (by decide)
  rw [Listing.atomicAt] at m
  rw [show indexed (0 : Fin 17) 1 = rename (three 0 1 0) (indexed 0 1) from rfl,
    Force.trRename,SetArithmetic.three_map] at e
  rw [show functional (0 : Fin 17) = rename (three 0 0 0) (functional 0) from rfl,
    Force.trRename,SetArithmetic.three_map] at k
  exact ⟨pad m (by decide),pad e (by decide),pad k (by decide)⟩

theorem Given.value (h : Given Γ α ρ q δ g) (c : Frame ps Γ α W M L H t ρ j)
    (ni : Pf Γ (named (targetSite α) i) 512) (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T)) :
    Pf Γ (memAt (targetSite α) q a (t 5)) (55*T) := by
  have b := context c h ni na
  have r : Bundle.Ready Γ (targetSite α) q (supportArgs g δ i a t ρ) (entry 0 2 3 :: tests) (52*T) := by
    refine ⟨⟨fun P m => ?_⟩,b.live,b.names⟩
    rcases List.mem_cons.mp m with rfl|m
    · rw [show entry (0 : Fin 17) 2 3 = rename (three 0 2 3) (entry 0 1 2) from rfl,
        Force.trRename,SetArithmetic.three_map]
      exact pad row (by decide)
    exact b.lookup P m
  have z := r.force valueIn le_rfl (by
    intro P m
    rcases List.mem_cons.mp m with rfl|m
    · decide +kernel
    exact sizes P m) (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at z
  exact pad z (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
