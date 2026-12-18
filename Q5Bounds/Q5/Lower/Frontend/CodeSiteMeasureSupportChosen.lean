import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportReceipt

/-! # Choosing images for a short intersection -/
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
open private Measure.Seed.Support.Pick.argsLive
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen

private theorem keepRow (row : RowAt Γ α S J p a x b) (e : Force.extend f Γ Δ) :
    RowAt Δ (f ∘ α) (f S) (f J) (f p) (f a) (f x) (f b) := by
  have h := carryTr e row.row
  rw [SetArithmetic.three_map] at h
  exact ⟨carry e row.live,carry e row.image,carry e row.old,carry e row.link,
    carryEq e row.same,h⟩

private theorem atThree (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nd : Pf Γ (named (targetSite α) (ρ 4)) 512)
    (nc : Pf Γ (named (targetSite α) C) 512)
    (fr : Pf Γ (Select.frozen (targetSite α) C (args (ρ 4) δ g (ρ 4)) test) 0)
    (idx : Link Γ α S q δ δ (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) (2*T)) :
    Pf Γ .bot (318*T) := by
  have sub := (split (Listing.basis c.frame.head.origin) giv.live nc nd giv.index giv.graph fr).1
  have mc := c.frame.subsetFifth giv.live pin nc sub
  have md := c.frame.domainFifth giv.live pin
  have mg := (giv.outputs c.frame).1
  refine pad (c.withThree (d:=317*T) giv.live pin nc nd giv.graph (pad mc (by decide)) md
    (pad mg (by decide)) ?_) (by decide)
  intro m Δ f i s x y z X Y G vs sq lc ld lg
  let last := c.map i
  have A := Listing.basis last.frame.head.origin
  have vq := carryValid i giv.live
  have index := (idx.map i).lower A vq vs sq
  have n := carryTr i no
  rw [slotsMap] at n
  have deny := Force.down A.order (by decide +kernel) (pad vq (by decide)) (pad vs (by decide)) sq n
  refine pad ((giv.map i).below (d:=316*T+10) last.frame vs sq ?_) (by decide)
  intro Λ j' _ here
  let ij := comp i j'
  have frozen := carry ij fr
  rw [Select.frozenMap,argsMap] at frozen
  have result := combine derive tfr (c.map ij) here (carry ij nd) (carry ij nc) frozen
    ((index.map j').grow (by decide)) (keepRow lc j') (keepRow ld j') (keepRow lg j')
  have self := Force.self (A.map j').order (pad here.live (by decide))
  have bad := Force.mp (e:=3*T) (by decide +kernel) result (pad here.live (by decide))
    (pad self (by decide)) (pad (carryTr j' deny) (by decide +kernel))
  rw [Union.botAt] at bad
  exact pad bad (by decide)

private theorem atFixed (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (idx : Link Γ α S q δ δ (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) (2*T)) :
    Pf Γ .bot (319*T) := by
  refine pad (short (d:=318*T+50) (c.frame.ready.names 4) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i nd
  refine pad ((c.map i).withFrozen (d:=318*T) paid small (args (ρ 4) δ g (ρ 4))
    (Measure.Seed.Support.Pick.argsLive nd (carry i giv.index) (carry i giv.graph) nd) ?_)
    (by decide)
  intro m Δ f e C nc fr
  let ie := comp i e
  rw [argsMap] at fr
  have denial := carryTr ie no
  rw [slotsMap] at denial
  exact atThree derive tfr (c.map ie) (giv.map ie) (carryEdge ie pin) (carry e nd)
    nc fr (idx.map ie) denial

theorem atMap (derive : Measure.Pr receipt (goal 5 2 3 0 1) 10000)
    (paid : test ∈ ps) (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (giv : Given Γ α ρ q δ g)
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 4) δ g (ρ 5) (ρ 6)) denial) 512) :
    Pf Γ .bot (320*T) := by
  refine pad (c.withFixed (d:=319*T+20) giv.live giv.pin giv.index (pad giv.low (by decide)) ?_)
    (by decide)
  intro m Δ f e r x vr rq nx sx xx ix
  let now := c.map e
  have A := Listing.basis now.frame.head.origin
  have idx := Link.fixed (α:=f ∘ α) (S:=f S) (p:=r) (a:=f δ) (carry e giv.index) nx sx xx ix
  have n := carryTr e no
  rw [slotsMap] at n
  have bad := Force.down A.order (by decide +kernel) (pad (carryValid e giv.live) (by decide))
    (pad vr (by decide)) (pad rq (by decide)) n
  refine pad ((giv.map e).below (d:=319*T) now.frame vr (pad rq (by decide)) ?_) (by decide)
  intro Ξ j' pin curr
  exact atFixed derive paid tfr (now.map j') curr pin (idx.map j')
    (pad (carryTr j' bad) (by decide +kernel))

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
