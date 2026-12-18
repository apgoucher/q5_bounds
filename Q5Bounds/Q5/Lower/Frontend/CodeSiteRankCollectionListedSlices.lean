import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedNames
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageOrder

/-! Obtain the early name sets and apply the binary registry to them. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open GraphKit.Orders (carrierF)
open GraphKit (depth_rename)
open Hierarchy.FirstHead (hierarchyLaw table carrierExists)
open Order.Compose.Joint.Ordinals (headClosed)
open Prepared.Bearing.HeadSite (graphSlots)
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
open private Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.Arrows.first Prepared.Bearing.HeadSite.Five.fixes
    Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
variable {θ C D N A U : Fin n}

private theorem withCarrier (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : CheckRank.Frame Γ θ L)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C, Pf Δ (Order.describes carrierF C (f θ)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^114) := by
  let P := Q5Bounds.Theory.ordinalFormula θ
  let Q := Order.Compose.level θ L
  let Ξ := Q :: P :: Γ
  have j : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have g := comp e j
  have k := (headClosed (setupTheory (earlyTheory Ω))).map g
  have ind : Order.closed n hierarchyLaw ∈ Ξ := k _ (orderInputs _).levels
  have pay : Order.closed n (PathSeparate.sepF carrierF) ∈ Ξ :=
    paidAt g h Paid.carrier (.tail _ (.tail _ List.mem_cons_self))
  have c := carrierExists (s:=θ) (L:=L) ind pay (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have t := (c.inlineProof (Order.extra P a.lev)).inlineProof (ordOfReg a.reg)
  have ids : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ (fun _ : Fin 1 => θ)) = two 0 θ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [table,Line.rename_ex,ids] at t
  let E := Order.describes carrierF 0 θ.succ
  have r := go (Order.added E Γ) 0 (get List.mem_cons_self)
  have b : depth E ≤ 430 := (depth_rename ..).le.trans
    (GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation 1 0 0).trans (by decide)))
  have z : price (ex E) + 64 ≤ Force.K := by
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (t.exE (q:=.bot) r z (of_decide_eq_true rfl)) (by omega)

theorem withSlice (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : FamilySite.Data Γ (targetSite α) W θ L (α 11) M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C N, Slice Δ (f ∘ α) (f W) (f M) (f θ) (f L) C N → Pf Δ .bot d) :
    Pf Γ .bot (d+T) := by
  let Λ := earlyTheory Ω
  have k := (headClosed (setupTheory Λ)).map e
  have paid : closedAtInput domainLaw ∈ site Ω := retained List.mem_cons_self
  have law : Order.closed n domainLaw ∈ Γ := k _ (setupKept (keptInitial paid))
  have l : Hit Γ (ex (Order.Compose.level θ.succ 0)) 1024 :=
    ⟨pad a.low.layer.existsLevel.pf (by decide),a.low.layer.existsLevel.size⟩
  have s := nameDomain a.low.ground (pad (ordOfReg a.low.reg) (by decide)) l law
  let P := names 0 θ.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have t : Pf Ξ .bot (d+2^114+2048) := by
    refine Union.withOrder (d:=d+2^114) (comp e i) (a.low.ground.equality.map i) ?_
    intro Δ j _ O
    have w := comp i j
    refine withCarrier (d:=d) (comp e w) h (a.low.map w) ?_
    intro m Θ f r C c
    have p := comp w r
    have u := a.map p
    obtain ⟨Z,q⟩ := Power.Recode.Common.registered (comp e p) u.low u.high (O.map r) u.rise
    have old : Pf Ξ P 0 := get List.mem_cons_self
    have v := carry (comp j r) old
    rw [show P = names 0 θ.succ by rfl,namesMap] at v
    exact go p C (f 0) ⟨u,c,v,Z,q⟩
  have b : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) t b (of_decide_eq_true rfl)) (by unfold T;omega)

theorem namesMove (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Pf Γ (names N (α 6)) 0) (b : Pf Γ (names S (α 8)) 0) :
    Pf Γ (entry (α 5) N S) (T+587) := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have k := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (entry (α 5) (α 6) (α 8)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.first k).inlineProof h
  exact ((Measure.Pinned.registryAt _).map e).maps ((Measure.Pinned.equalityAt (earlyTheory Ω)).map e)
    Measure.Pinned.namesDef (h:=T) (by decide) (pad r (by decide))
    (pad a (by decide)) (pad b (by decide))

theorem zeroMove (e : Force.extend α (expanded (target (site Ω))) Γ)
    (k : CheckRank.Frame Γ (α 6) (α 12)) (emptyZ : Pf Γ (empty z) 0) :
    Pf Γ (entry (α 5) z z) T := by
  have h := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at h
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof h
  have t := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((t.atSlot z).ap (k.emptyMember (pad emptyZ (by decide)))).pf (by decide)

end Cross.Listed
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
