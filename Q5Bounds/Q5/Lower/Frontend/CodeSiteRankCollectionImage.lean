import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection

/-! # The intermediate listing for Collection

Allocate the empty-tag listing at λ alongside those at κ and a, in the
same final name domain. The old listing is a literal subset of Vκ and
therefore lives in Vλ. Its empty tag is active at every condition.

The remaining input `Transfer` uses only two formulas. For the positive
test send an entry of R on two names in Vκ to an entry of its image J.
For the negative test reflect the existence of a bound in the λ listing
for J back to one in the κ listing for R. Both tests must use the same
J. A proof through the signed graph action at the cut must also compare
these two formulas on old names between the cut and the final order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open GraphKit.Orders (regularF)
open Order.Compose (done trans)
open Order.Compose.Joint.Ordinals (regulars headClosed)
open Force (Pf T named get pad carry comp carryValid carryEdge tr edge)
open Decide
open Atoms.EqLogic (memAt)
open Measure.Pinned (targetSite)
open Prepared.Bearing (anchor)
open Prepared.Bearing.HeadSite (expanded graphSlots)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Order.Given Order.Given.mk Order.Given.left Order.Given.right Order.Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Prepared.Bearing.Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open private Upper.positions from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
open private Measure.Seed.Support.firstEdge from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge
open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {U W M V L p : Fin n}

attribute [local irreducible] Force.tr memAt

def middle (α : Fin 19 → Fin n) (L θ : Fin n) (j : Fin 19) :=
  if j = 6 then θ else if j = 12 then L else α j

structure MiddleAt (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (L V W M θ : Fin n) : Prop where
  un : Universe Γ (middle α L θ) V W M
  arrow : Pf Γ (entry (α 5) (α 6) θ) 192
  above : Pf Γ (.mem (α 6) θ) 950

def Middle (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (L V W M : Fin n) : Prop :=
  ∃ θ, MiddleAt Γ α L V W M θ

theorem MiddleAt.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {θ} (u : MiddleAt Γ α L V W M θ) (i : Force.extend f Γ Δ) :
    MiddleAt Δ (f ∘ α) (f L) (f V) (f W) (f M) (f θ) :=
  ⟨⟨u.un.data.map i,carry i u.un.name,Decide.CheckSeparation.carryDescription i u.un.law⟩,
    carry i u.arrow,carry i u.above⟩

private theorem place {j : Fin 8 → Fin n} (a : Pf Γ (rename j anchor) 0)
    (low : Pf Γ (.mem W (j 1)) 24) :
    Pf Γ (regularF (j 3)) 512 ∧ Pf Γ (.mem (j 3) (j 6)) 596 ∧
      Pf Γ (.mem W (j 3)) 596 := by
  have t := Order.Given.mk a ((GraphKit.depth_rename j anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split t)
  have stages := Order.Given.left (Order.Given.split u)
  have s := Order.Given.right (Order.Given.split stages)
  have r := Order.Given.right (Order.Given.split s)
  have reg := Prepared.Bearing.Pin.reg (Order.Given.left (Order.Given.split r)) (by decide)
  have h := regulars a
  have up := Prepared.Bearing.HeadSite.PinBuild.ordinal h.2.1
  have down := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have la := (Upper.positions a low).2.2.2
  exact ⟨reg,trans up h.2.2 la,trans down (Measure.Seed.Support.firstEdge a) low⟩

private theorem listing (θ : Fin n) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (reg : Pf Γ (regularF θ) 24)
    (rise : Pf Γ (.mem θ (α 11)) 24)
    (small : Pf Γ (.mem W θ) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L V, Universe Δ (middle (f ∘ α) L (f θ)) V (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^142+4096) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have fr := un.data.high.below rise
  have t := fr.existsLevel
  have i := Union.opening t
  have reg' := carry i reg
  rw [Order.Compose.renReg] at reg'
  have low : CheckRank.Frame _ θ.succ 0 :=
    ⟨fr.ground.map i,reg',pad t.opened.pf (by decide)⟩
  have ext := comp e i
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) ext)
  have u := un.data.map i
  have h : FamilySite.Data _ ((targetSite α).map Fin.succ) W.succ θ.succ 0 (α 11).succ M.succ :=
    ⟨low,u.high,carry i small,carry i rise,u.nums,u.carrier,u.names⟩
  have res := Listing.choose (q:=.bot) (d:=d) h k (setupSeparation Λ)
    ((headClosed (setupTheory Λ)).map ext) (of_decide_eq_true rfl) (by
      intro m Δ f j V law live
      exact go (comp i j) (f 0) V ⟨h.map j,live,law⟩)
  exact pad (t.elim (p:=.bot) (done res) (of_decide_eq_true rfl)) (by omega)

theorem placeFirst {θ z y : Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (r : Prepared.Bearing.Saddle Γ (α ∘ graphSlots) θ z y) :
    Pf Γ (regularF θ) 512 ∧ Pf Γ (.mem θ (α 11)) 1024 ∧ Pf Γ (.mem W θ) 1024 ∧
      Pf Γ (.mem (α 6) θ) 950 ∧ Pf Γ (.mem θ (α 8)) 1024 := by
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  let P := rename (α ∘ graphSlots) anchor
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨reg,rise,_⟩ := place (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have t := Prepared.Bearing.stageRegular r.ls
  have ot := Prepared.Bearing.HeadSite.PinBuild.ordinal t
  have o := Prepared.Bearing.HeadSite.PinBuild.ordinal reg
  have lt := (trans o (Order.extra P r.yt) (Order.extra P r.ly)).inlineProof a
  have top := Order.Compose.ordOfReg un.data.high.reg
  have k := trans ot r.zl r.kz
  exact ⟨t,pad (trans top (rise.inlineProof a) lt) (by decide),
    pad (trans ot k un.data.small) (by decide),pad k (by decide),pad lt (by decide)⟩

theorem withMiddle (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L V, Middle Δ (f ∘ α) L V (f W) (f M) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^143) := by
  refine pad (Prepared.Bearing.withExpandedSaddle (d:=d+2^142+12000) e ?_) (by omega)
  intro m Δ f i θ z y saddle
  have t := un.map i
  have u := comp e i
  obtain ⟨reg,rise,small,kl,_⟩ := placeFirst u t saddle
  let Q := regularF θ
  let R := HF.Formula.mem θ (f (α 11))
  let S := HF.Formula.mem (f W) θ
  let Ξ := S :: R :: Q :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have iu := comp u j
  have tj := t.map j
  have r := listing θ (d:=d) (α:=f ∘ α) iu tj
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (by
      intro k Θ g a L V v
      have b := comp j a
      exact go (comp i b) L V ⟨g θ,v,carry b saddle.low,carry b kl⟩)
  have b := r.inlineProof (Order.extra R (Order.extra Q small))
  exact pad ((b.inlineProof (Order.extra Q rise)).inlineProof reg) (by omega)

theorem memberAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (mid : Middle Γ α L V W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (memAt (targetSite α) p U V) (4*T) := by
  obtain ⟨θ,mid,_,kl⟩ := mid
  have inside : Inside Γ (targetSite α) L U (2^243) :=
    ⟨pad (CheckRank.subsetIn un.data.low mid.data.low kl (Family.tagSubset un.law)) (by decide),
      pad un.name (by decide)⟩
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map e
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  have act := inside.activate mid.data mid.law pair zero p
  exact pad (childMember (basis e) vp act) (by decide)

/-- The three listings have been chosen in one context. The only extra
name requested here is the image of the representative relation. -/
def Transfer (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    ∀ {A H}, Universe Γ (Upper.index α A) H W M →
    ∀ {L V}, Middle Γ α L V W M →
    ∀ p R x, Pf Γ (Force.valid (targetSite α) p) 512 →
      Pf Γ (edge (targetSite α) p (α 13)) (2*T) →
      Inside Γ (targetSite α) A R T → Inside Γ (targetSite α) (α 12) x (57+2^120) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ J, Pf Δ (named (targetSite (f ∘ α)) J) T →
        Rows Δ (targetSite (f ∘ α)) (f p) (f (α 12)) (f R) J →
        (Pf Δ (tr (targetSite (f ∘ α)) (f p) (three J (f x) (f V)) bound) (280*T) →
          Pf Δ (tr (targetSite (f ∘ α)) (f p) (three (f R) (f x) (f U)) bound) (290*T)) →
        Pf Δ .bot (291*T)) → Pf Γ .bot (308*T)

theorem Transfer.lift (h : Transfer Ω) : Lift Ω := by
  intro n Γ α e U W M un A H hi p R x vp below old low go
  refine pad (withMiddle (d:=308*T) e un ?_) (by decide)
  intro m Δ f i L V mid
  have e' := comp e i
  have un' := un.map i
  have hi' := Upper.move hi i
  have v := carryValid i vp
  have member := memberAt e' un' mid v
  refine h e' un' hi' mid (f p) (f R) (f x) v (carryEdge i below) (old.map i) (low.map i) ?_
  intro k Θ g j J live over back
  have mem := Foundation.carryMem j member
  exact go (comp i j) J (g V) ⟨live,pad mem (by decide),over,back⟩

theorem ofTransfer {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (h : Transfer (Funded.inputs ps)) : Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofLift run h.lift

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
