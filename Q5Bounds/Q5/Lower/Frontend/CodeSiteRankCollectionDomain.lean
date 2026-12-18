import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionEarly

/-! # The graph on the old name domain

The name-set Separation instance paid for in the original site can
be instantiated at a. The graph links that set with the final name
carrier, so downward closure supplies an image for any old name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (carrierF)
open Order.Compose (done Hit Goal ordOfReg level)
open Order.Compose.Joint.Ordinals (headClosed)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded graphSlots)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.fixes Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
open private Upper.positions from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {U W M H L S x p R J : Fin n}

structure Domain (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (W M L S : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W (α 9) L (α 11) M
  carrier : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  namesAt : Pf Γ (names S (α 9)) 0
  rise : Pf Γ (.mem (α 6) (α 9)) (2^120)

theorem Domain.map (h : Domain Γ α W M L S) (i : Force.extend f Γ Δ) :
    Domain Δ (f ∘ α) (f W) (f M) (f L) (f S) := by
  have a := carry i h.carrier
  have b := carry i h.namesAt
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  rw [namesMap] at b
  exact ⟨h.data.map i,a,b,carry i h.rise⟩

theorem Domain.old (h : Domain Γ α W M L S)
    (l : Inside Γ (targetSite α) L x d) : Pf Γ (.mem x S) (d+d+2^115) :=
  Early.restrictName h.data h.carrier h.namesAt l

theorem Domain.small (h : Domain Γ α W M L S) (u : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120)) : Pf Γ (.mem x S) T := by
  have low : Inside Γ (targetSite α) L x (2^123) :=
    ⟨pad (CheckRank.memberIn u.data.low h.data.low h.rise l.low) (by decide),
      pad l.live (by decide)⟩
  exact pad (h.old low) (by decide)

theorem Domain.listed (h : Domain Γ α W M L S) (u : Universe Γ α U W M) :
    Pf Γ (.mem U S) T := by
  have low : Inside Γ (targetSite α) L U (2^123) :=
    ⟨pad (CheckRank.subsetIn u.data.low h.data.low h.rise (Family.tagSubset u.law)) (by decide),
      pad u.name (by decide)⟩
  exact pad (h.old low) (by decide)

theorem fixed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120)) : Pf Γ (entry (α 5) x x) T := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof h
  have t := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((t.atSlot x).ap l.low).pf (by decide)

private theorem levelExists (a : CheckRank.Frame Γ (α 9) L) :
    Hit Γ (ex (level (α 9).succ 0)) 1024 := by
  exact ⟨pad a.layer.existsLevel.pf (by decide),a.layer.existsLevel.size⟩

private theorem riseAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) :
    Pf Γ (.mem (α 6) (α 9)) (2^120) := by
  let P := rename (α ∘ graphSlots) Prepared.Bearing.anchor
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have r := Upper.positions (j:=α ∘ graphSlots) h (Order.extra P un.data.small)
  have t : Pf Γ (.mem (α 6) (α 8)) 950 :=
    carry e (Measure.Seed.Support.groundCardEdge _)
  have u := Order.Compose.trans (Prepared.Bearing.HeadSite.PinBuild.ordinal r.1)
    r.2.2.2 (Order.extra P t)
  exact pad (u.inlineProof a) (by decide)

theorem withDomain (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Domain Δ (f ∘ α) (f W) (f M) (f L) S → Pf Δ .bot d) :
    Pf Γ .bot (d+2*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (headClosed (setupTheory Λ)).map e
  have paid : closedAtInput domainLaw ∈ site Ω := retained List.mem_cons_self
  have law : Order.closed n domainLaw ∈ Γ := k _ (setupKept (keptInitial paid))
  have data : FamilySite.Data Γ (targetSite α) W (α 9) L (α 11) M := hi.data
  have s := nameDomain data.low.ground (pad (ordOfReg data.low.reg) (by decide))
    (levelExists (α:=α) data.low) law
  let P := names 0 (α 9).succ
  let Q := Order.describes carrierF (α 3).succ (α 9).succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Force.addContext Ξ Q
  have a := comp i j
  have entryC := carry (comp e i) (Prepared.Bearing.HeadSite.facts _).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at entryC
  have t : Domain (Q :: Ξ) ((id ∘ Fin.succ) ∘ α) W.succ M.succ L.succ 0 :=
    ⟨data.map a,get List.mem_cons_self,get (.tail _ List.mem_cons_self),carry a (riseAt e un)⟩
  have out := (go a 0 t).inlineProof entryC
  have h : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) out h (of_decide_eq_true rfl)) (by unfold T;omega)

theorem Domain.withImage (h : Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) L R T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (.mem (f R) (f S)) 0 → Pf Δ (entry (f (α 5)) (f R) J) 0 →
        Pf Δ (named (targetSite (f ∘ α)) J) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+8*T) := by
  let P := HF.Formula.mem R S
  let Ξ := P :: Γ
  let Q := entry (α 5).succ R.succ 0
  let Θ := Q :: Ξ.map (rename Fin.succ)
  let A := named (targetSite (Fin.succ ∘ α)) 0
  have i := Force.addContext Γ P
  have j := Order.added Q Ξ
  have k := Force.addContext Θ A
  have t := comp i j
  have z := comp t k
  have im := Measure.Pinned.namesImage e (x:=S) (pad h.namesAt (by decide))
  have down : Pf Γ (Measure.Pinned.downward (α 5)) 192 :=
    carry e (Measure.Pinned.downwardAt _)
  have yes : Pf Ξ (Measure.Pinned.image (α 5) R) (T+635+8) :=
    Measure.Pinned.Signed.belowImage (pad (Order.extra P down) (by decide))
      (Order.extra P im) (get List.mem_cons_self)
  have s' := h.map t
  have mem : Pf Θ (.mem R.succ S.succ) 0 :=
    carry j (get (u:=P) List.mem_cons_self)
  have l' : Pf Θ A (T+709) :=
    Measure.Pinned.namedAt (x:=R.succ) (z:=S.succ) (y:=0) (comp e t)
      (pad s'.namesAt (by decide)) (get List.mem_cons_self) (pad mem (by decide))
  have b := go z 0 (Order.extra A mem) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r := yes.exE (q:=.bot) (b.inlineProof l') (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (r.inlineProof (h.old l)) (by unfold T;omega)

open Measure.Pinned (validAt)
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {A V : Fin n}

attribute [local irreducible] tr

theorem mapMiddle (u : Universe Γ (middle α L) V W M) (i : Force.extend f Γ Δ) :
    Universe Δ (middle (f ∘ α) (f L)) (f V) (f W) (f M) :=
  ⟨u.data.map i,carry i u.name,Decide.CheckSeparation.carryDescription i u.law⟩

/-- On both tuples all source slots belong to the chosen old domain.
The relation has its actual graph image J, while the critical arguments
have been shown to be fixed by this same graph. -/
structure Action (Ω : List (HF.Formula 1)) : Prop where
  positive : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {p y z R J},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem y S) T → Pf Γ (.mem z S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) y y) T → Pf Γ (entry (α 5) z z) T →
    Pf Γ (tr (targetSite α) p (three y z R) row) (34*T) →
    Pf Γ (tr (targetSite α) p (three y z J) row) (250*T)
  negative : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Universe Γ (middle α L) V W M → ∀ {p R x J},
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Pf Γ (.mem R S) T → Pf Γ (.mem x S) T → Pf Γ (.mem U S) T →
    Pf Γ (entry (α 5) R J) T → Pf Γ (entry (α 5) x x) T →
    Pf Γ (tr (targetSite α) p (three J x V) bound) (280*T) →
    Pf Γ (tr (targetSite α) p (three R x U) bound) (290*T)

theorem Action.rows (h : Action Ω) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (a : Domain Γ α W M A S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (r : Pf Γ (.mem R S) 0) (j : Pf Γ (entry (α 5) R J) 0) :
    Rows Γ (targetSite α) p (α 12) R J := by
  intro m Δ f i q y z vq qp ly lz yes
  have e' := comp e i
  have u' := u.map i
  have a' := a.map i
  have D := basis e'
  have link := Foundation.chain D (validAt e') (pad (carryValid i vp) (by decide))
    (pad vq (by decide)) qp (carryEdge i pin)
  exact h.positive e' a' vq (pad link (by decide)) (pad (carry i r) (by decide))
    (a'.small u' ly) (a'.small u' lz) (pad (carry i j) (by decide))
    (fixed e' ly) (fixed e' lz) yes

theorem Action.transfer (h : Action Ω) : Transfer Ω := by
  intro n Γ α e U W M u A H hi L V mid p R x vp pin old low go
  refine pad (withDomain (d:=305*T) e u hi ?_) (by decide)
  intro m Δ f i S a
  have e' := comp e i
  refine pad (a.withImage (d:=295*T) e' (old.map i) ?_) (by decide)
  intro k Θ g j J mem link live
  have z := comp i j
  have e'' := comp e z
  have u' := u.map z
  have a' := a.map j
  have mid' := mapMiddle mid z
  have sm := low.map z
  have v := carryValid z vp
  have l := carryEdge z pin
  refine pad (go z J (pad live (by decide)) (h.rows e'' u' a' v l mem link) ?_) (by decide)
  exact h.negative e'' a' u' mid' v (pad l (by decide))
    (pad mem (by decide)) (a'.small u' sm) (a'.listed u')
    (pad link (by decide)) (fixed e'' sm)

theorem ofAction {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (h : Action (Funded.inputs ps)) : Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofTransfer run h.transfer

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
