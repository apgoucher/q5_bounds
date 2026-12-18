import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportLogic

/-! # Reading the image sequence at each fixed index -/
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
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeRows

private def deny : HF.Formula 5 :=
  .all (.imp (andF (entry 5 1 0) (entry 4 2 0)) .bot)

private theorem reject {w : Force.Site n} {σ : Fin 5 → Fin n}
    (A : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s q) (T+5))
    (no : Pf Γ (tr w q σ deny) 512)
    (nb : Pf Γ (named w b) T)
    (left : Pf Γ (tr w s (three (σ 4) (σ 0) b) (entry 0 1 2)) (301*T))
    (right : Pf Γ (tr w s (three (σ 3) (σ 1) b) (entry 0 1 2)) (271*T)) :
    Pf Γ .bot (302*T) := by
  have l : Pf Γ (tr w s (Fin.cases b σ) (entry 5 1 0)) (301*T) := by
    rw [show entry (5 : Fin 6) 1 0 = rename (three 5 1 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact left
  have r : Pf Γ (tr w s (Fin.cases b σ) (entry 4 2 0)) (301*T) := by
    rw [show entry (4 : Fin 6) 2 0 = rename (three 4 2 0) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad right (by decide)
  have y := Decide.both A.order vs (by decide +kernel) (by decide +kernel) l r
  unfold deny at no
  have t := Force.mp (by decide +kernel) (Force.allE (by decide +kernel) no nb)
    (pad vs (by decide)) (pad sq (by decide)) y
  rw [Union.botAt] at t
  exact pad t (by decide)

private theorem valueAt (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (lg : Link Γ α S q g G (3*T))
    (ni : Pf Γ (named (targetSite α) i) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (row : Pf Γ (tr (targetSite α) q (three g i a) (entry 0 1 2)) (10*T))
    (no : Pf Γ (tr (targetSite α) q (Fin.cases a (Fin.cases i (three g G (ρ 5)))) deny) 512) :
    Pf Γ .bot (305*T) := by
  have old := giv.belowIndex c.frame ni na row
  have rank := giv.value c.frame ni na row
  refine pad (c.withFixed (d:=304*T) giv.live giv.pin ni old ?_) (by decide)
  intro m Δ f e r x vr rq nx sx xx ix
  let now := c.map e
  have A := Listing.basis now.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e giv.live) vr now.frame.ready.live rq
    (carryEdge e giv.pin)
  have ma := lower A (carryValid e giv.live) vr (pad rq (by decide))
    (pad (Foundation.carryMem e rank) (by decide))
  have li := Link.fixed (α:=f ∘ α) (S:=f S) (p:=r) (a:=f i) (carry e ni) nx sx xx ix
  refine pad (now.withRepresentative (d:=303*T) vr (pad rp (by decide)) (carry e na) ma ?_)
    (by decide)
  intro l Ξ k z s y b vs sr rep
  let ez := comp e z
  let last := c.map ez
  have B := Listing.basis last.frame.head.origin
  have sq := Collection.nextEdge B (carryValid z vr) vs (pad (carryValid ez giv.live) (by decide))
    sr (carryEdge z rq)
  have graph := (lg.map ez).lower B (carryValid ez giv.live) vs sq
  have idx := (li.map z).lower B (carryValid z vr) vs (pad sr (by decide))
  have val := Link.ofRow B vs (carry ez na) rep.here
  have er := carryTr ez row
  rw [SetArithmetic.three_map] at er
  have trn := Force.down B.order (by decide +kernel) (pad (carryValid ez giv.live) (by decide))
    (pad vs (by decide)) sq er
  refine pad ((giv.map ez).below (d:=302*T) last.frame vs sq ?_) (by decide)
  intro Λ j' _ cur
  have proof := tfr.send (last.map j') cur.live cur.pin
    ((graph.map j').grow (show _ ≤ 4*T by decide)) ((idx.map j').grow (by decide))
    ((val.map j').grow (by decide)) (by decide) (by decide +kernel)
    (Collection.Cross.downEntry 0 1 2) (by decide) (pad (carryTr j' trn) (by decide +kernel))
  have denial := carryTr (comp ez j') no
  have image := carryTr j' rep.row
  exact reject (B.map j') cur.live (carryEdge j' sq) denial
    (carry j' rep.image) image proof

theorem transferValues (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ p δ g)
    (lg : Link Γ α S p g G (2*T)) :
    Pf Γ (tr (targetSite α) p (three g G (ρ 5)) (bridge 0 1 2)) (307*T) := by
  unfold bridge
  refine pad (Decide.forallI (d:=306*T+26) (by decide +kernel) ?_) (by decide)
  intro m Δ f e i ni
  refine Decide.forallI (d:=306*T+20) (by decide +kernel) ?_
  intro l Ξ k v a na
  refine Decide.belowI (d:=306*T+10) (by decide +kernel) ?_
  intro j₀ Λ r z q vq qp er
  change Pf _ (tr _ _ _ (HF.Formula.imp deny .bot)) _
  refine Decide.belowI (d:=306*T) (by decide +kernel) ?_
  intro j₁ Υ w o s vs sq no
  rw [Union.botAt]
  let all := comp (comp e v) (comp z o)
  let last := c.map all
  have A := Listing.basis last.frame.head.origin
  have vp := carryValid all giv.live
  have sp := Collection.nextEdge A (carryValid o vq) vs (pad vp (by decide)) sq (carryEdge o qp)
  have link := (lg.map all).lower A vp vs sp
  rw [show entry ((0 : Fin 3).succ.succ) 1 0 = rename (three 2 1 0) (entry 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at er
  have t₀ := carryTr o er
  rw [SetArithmetic.three_map] at t₀
  have row := Collection.advance A (carryValid o vq) vs sq t₀ (by decide +kernel)
  simp only [Foundation.mapCases,SetArithmetic.three_map] at no
  refine pad ((giv.map all).below (d:=305*T) last.frame vs sp ?_) (by decide)
  intro Φ e' _ h
  exact valueAt tfr (last.map e') h ((link.map e').grow (by decide))
    (carry (comp (comp v (comp z o)) e') ni) (carry (comp (comp z o) e') na)
    (pad (carryTr e' row) (by decide)) (carryTr e' no)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
