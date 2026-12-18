import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRules
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedForward
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair

/-! # Moving between the two orders at the chosen pin

The two ordinal inductions used by the order comparison already occur
in the head assignments. The additional induction compares the two
atomic forcing tables on old names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (Hit Goal done)
open Order.Compose.Joint.Ordinals (headClosed head)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Measure.Pinned (sourceSite targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five (keptInitial)
open private Prepared.Bearing.HeadSite.Five.ordinalRule
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω Λ : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W M L A S x y z p c R J V D : Fin n}

attribute [local irreducible] tr

def Payment (Ω : List (HF.Formula 1)) : Prop :=
  ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω

namespace Cross
open Order.Compose.Joint.Ordinals
open Hierarchy.FirstHead (edgeOfPower hierarchyLaw powerLaw table)

abbrev earlyTheory (Ω : List (HF.Formula 1)) := Prepared.Bearing.HeadSite.Five.initial (site Ω)

theorem paidCollection (Ω : List (HF.Formula 1)) : Atoms.Equation.Instances (earlyTheory Ω) :=
  collectionInputs _

private theorem more {Ψ : List (HF.Formula n)} {u : HF.Formula n} (h : Γ ⊆ Ψ) :
    u :: Γ ⊆ u :: Ψ := by
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  · exact .tail _ (h m)

private theorem mono (h : Ω ⊆ Λ) : setupTheory Ω ⊆ setupTheory Λ := by
  repeat apply more
  exact h

private theorem headMono (h : Ω ⊆ Λ) : expanded Ω ⊆ expanded Λ := by
  have m {n k : Nat} {Γ Ξ : List (HF.Formula n)} {f : Fin n → Fin k}
      (i : Γ ⊆ Ξ) : Γ.map (rename f) ⊆ Ξ.map (rename f) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (i hy)
  exact more (m (more (m (more (more (m (more h)))))))

theorem oldHead (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Force.extend α (Order.Compose.Joint.Ordinals.head (earlyTheory Ω)) Γ := by
  have a := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have b := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have sub : Order.Compose.Joint.Ordinals.insert (earlyTheory Ω) ⊆ earlyTheory Ω := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact a
    rcases List.mem_cons.mp hp with rfl|hp
    · exact b
    exact hp
  exact fun _ hp => e _ (headMono (mono sub) hp)

theorem paidAt (e : Force.extend α (expanded (target (site Ω))) Γ) (h : Payment Ω) :
    GroundRules.Ready Γ rules := by
  have c := (headClosed (setupTheory (earlyTheory Ω))).map e
  exact fun r hr => c _ (setupKept (keptInitial (retained (.tail _ (.tail _ (h r hr))))))

theorem compareAt (h : Payment Ω) :
    Foundation.Chain.ordinaryInput Literal.P ∈ earlyTheory Ω :=
  keptInitial (retained (.tail _ (.tail _ (h Paid.compare List.mem_cons_self))))

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem withEdge (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M L S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Pf Δ (Order.describes edgeF D (f (α 9))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^114) := by
  let P := Q5Bounds.Theory.ordinalFormula (α 9)
  let Q := Order.Compose.level (α 9) L
  let Ξ := Q :: P :: Γ
  have j : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ m)
  have g := comp e j
  have k := (headClosed (setupTheory (earlyTheory Ω))).map g
  have ind : Order.closed n hierarchyLaw ∈ Ξ := k _ (orderInputs _).levels
  have paid := paidAt g h
  have pow : Order.closed n powerLaw ∈ Ξ := paid Paid.power (.tail _ List.mem_cons_self)
  have eg : Order.closed n (PathSeparate.sepF edgeF) ∈ Ξ :=
    paid Paid.edge (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have c := edgeOfPower (s:=α 9) (L:=L) (a.data.low.ground.equality.map j)
    ind eg pow (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := (c.inlineProof (Order.extra P a.data.low.lev)).inlineProof
    (Order.Compose.ordOfReg a.data.low.reg)
  have ids : Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ (fun _ : Fin 1 => α 9)) = two 0 (α 9).succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [table,Line.rename_ex,ids] at t
  let E := Order.describes edgeF 0 (α 9).succ
  have r := go (Order.added E Γ) 0 (get List.mem_cons_self)
  have b : depth E ≤ 430 := (depth_rename ..).le.trans
    (GraphKit.Orders.dep_set _ GraphKit.Orders.dep_edge)
  have z : price (ex E) + 64 ≤ Force.K := by
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (t.exE (q:=.bot) r z (of_decide_eq_true rfl)) (by omega)

theorem withPoint (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Literal.Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) : Pf Γ .bot (d+2*T) := by
  have c := cutAt (oldHead e) (pad vp (by decide))
  let P := cutF p.succ (α 9).succ 0
  have i := Order.added P Γ
  have o := go i 0 ⟨pad (carry i vp) (by decide),get List.mem_cons_self⟩
  have z : price (ex P) + 64 ≤ Force.K := by
    have b : depth P ≤ 430 := Order.Compose.small (GraphKit.Orders.dep_cut ..)
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (c.exE (q:=.bot) o z (of_decide_eq_true rfl)) (by unfold T;omega)

theorem graphFacts (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (q : Literal.Point Γ α p c) (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T) :
    Hit Γ (Literal.both α D S p c x y) (2*T+1167) :=
  ⟨Literal.atoms (oldHead e) (paidCollection Ω) (compareAt h) (pad desc (by decide))
      (pad a.namesAt (by decide)) nx ny q,Order.Compose.small (Literal.bothDepth ..)⟩

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem runAt {τ : Fin 3 → Fin n} {B : HF.Formula 3}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Payment Ω) (a : Domain Γ α W M A S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T)) (sm : depth B ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D c, Pf Δ (Order.describes edgeF D (f (α 9))) 0 →
        Literal.Point Δ (f ∘ α) (f p) c →
        Pf Δ (edge (targetSite (f ∘ α)) (f p) (f (α 13))) T →
        Pf Δ (tr (targetSite (f ∘ α)) (f p) (f ∘ τ) B) d) :
    Pf Γ (tr (targetSite α) p τ B) (d+7*T) := by
  let P := tr (targetSite α) p τ B
  let Q := P.imp .bot
  let R := edge (targetSite α) p (α 13)
  let Ξ := R :: Q :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ z)
  have no : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have link : Pf Ξ (edge (targetSite α) p (α 13)) T := get List.mem_cons_self
  have bad : Pf Ξ .bot (d+1+2*T+2^114) := by
    refine withEdge (comp e i) h (a.map i) ?_
    intro m Δ f j D desc
    have s := comp i j
    refine withPoint (comp e s) (carryValid s v) ?_
    intro k Θ g o c pt
    have dt := carry o desc
    rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
    have l' := carryEdge (comp j o) link
    have ans := go (comp s o) (g D) c dt pt l'
    have denied := carry (comp j o) no
    unfold Q P at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at ans
    exact ap denied ans
  have z := bad.inlineProof (Order.extra Q l)
  apply z.impI.classical.enlarge _ (by unfold T;omega)
  have b : depth P ≤ 86+4*depth B := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  simp only [Q,price,depth,Force.K]
  omega

/-- The two comparisons with the cut and the signed evaluation in the
linked scope. The latter is only requested on the two formulas used by
Collection. -/
structure Comparison (Ω : List (HF.Formula 1)) : Prop where
  images : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)
  listed : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Universe Γ (middle α L) V W M → Pf Γ (entry (α 5) U V) (60*T)
  down : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (targetSite α) p σ row) (34*T) →
      Pf Γ (tr (sourceSite α D S) c σ row) (242*T)
  up : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D p c},
      Pf Γ (Order.describes edgeF D (α 9)) 0 → Literal.Point Γ α p c →
      ∀ σ : Fin 3 → Fin n, (∀ i, Pf Γ (.mem (σ i) S) T) →
      Pf Γ (tr (sourceSite α D S) c σ bound) (280*T+128) →
      Pf Γ (tr (targetSite α) p σ bound) (282*T)

private theorem atThree {Q : Fin n → Prop}
    (hx : Q x) (hy : Q y) (hz : Q z) : ∀ i, Q (three x y z i) :=
  Fin.cases hx (Fin.cases hy (Fin.cases hz fun i => i.elim0))

private theorem atLinks {x' y' z' g : Fin n}
    (hx : Pf Γ (entry g x x') T) (hy : Pf Γ (entry g y y') T) (hz : Pf Γ (entry g z z') T) :
    ∀ i, Pf Γ (entry g (three x y z i) (three x' y' z' i)) T :=
  Fin.cases hx (Fin.cases hy (Fin.cases hz fun i => i.elim0))

set_option maxHeartbeats 1200000 in
theorem Comparison.action (k : Comparison Ω) (paid : Payment Ω) : Action Ω := by
  constructor
  · intro n Γ α e W M A S a p y z R J vp l r s t j fy fz yes
    refine pad (runAt (d:=242*T+74) e paid a vp l (by decide) ?_) (by decide)
    intro m Δ f i D c desc q link
    have e' := comp e i
    have a' := a.map i
    have h := Force.carryTr i yes
    rw [SetArithmetic.three_map] at h ⊢
    have live : ∀ v, Pf Δ (.mem (three (f y) (f z) (f R) v) (f S)) T :=
      atThree (x:=f y) (y:=f z) (z:=f R) (Q:=fun x => Pf Δ (.mem x (f S)) T) (carry i s) (carry i t) (carry i r)
    have links : ∀ v, Pf Δ (entry (f (α 5)) (three (f y) (f z) (f R) v)
        (three (f y) (f z) (f J) v)) T :=
      atLinks (x:=f y) (y:=f z) (z:=f R) (x':=f y) (y':=f z) (z':=f J)
        (carry i fy) (carry i fz) (carry i j)
    have old := k.down e' a' desc q _ live h
    have sets := k.images e' a' desc _ _ row (Or.inl rfl) live links
    exact forwardOfImages (a:=row) (R:=D) (S:=f S) (x:=f p) (c:=c)
      (σ:=three (f y) (f z) (f R)) (τ:=three (f y) (f z) (f J))
      (k:=220*T) (h:=242*T) (oldHead e') (paidCollection Ω) (pad desc (by decide))
      q.live link q.cut sets (by decide) (by decide) (by decide) (by decide) old
  · intro n Γ α e W M A S a U u L V mid p R x J vp l r s t j fx yes
    refine pad (runAt (d:=283*T) e paid a vp l (by decide) ?_) (by decide)
    intro m Δ f i D c desc q link
    let P := entry (f (α 5)) (f U) (f V)
    let Ξ := P :: Δ
    have im := k.listed (comp e i) (a.map i) (u.map i) (mapMiddle mid i)
    have o := Force.addContext Δ P
    have io := comp i o
    have e' := comp e io
    have a' := a.map io
    have h := Order.extra P (Force.carryTr i yes)
    rw [SetArithmetic.three_map] at h ⊢
    have live : ∀ v, Pf Ξ (.mem (three (f R) (f x) (f U) v) (f S)) T :=
      atThree (x:=f R) (y:=f x) (z:=f U) (Q:=fun z => Pf Ξ (.mem z (f S)) T)
        (carry io r) (carry io s) (carry io t)
    have uv : Pf Ξ P T := get List.mem_cons_self
    have links : ∀ v, Pf Ξ (entry (f (α 5)) (three (f R) (f x) (f U) v)
        (three (f J) (f x) (f V) v)) T :=
      atLinks (x:=f R) (y:=f x) (z:=f U) (x':=f J) (y':=f x) (z':=f V)
        (carry io j) (carry io fx) uv
    have dt := Order.extra P desc
    have sets := k.images e' a' dt _ _ (Force.N bound) (Or.inr rfl) live links
    have old := backwardOfImages (a:=bound) (R:=D) (S:=f S) (x:=f p) (c:=c)
      (σ:=three (f R) (f x) (f U)) (τ:=three (f J) (f x) (f V))
      (k:=220*T) (h:=280*T) (oldHead e') (paidCollection Ω) (pad dt (by decide))
      (Order.extra P q.live) (Order.extra P link) (Order.extra P q.cut)
      sets (by decide) (by decide) (by decide) h
    have out := k.up e' a' dt (q.map o) _ live old
    apply (im.cut out).enlarge _ (by decide)
    have y : depth P = 24 := rfl
    have z : depth (tr (targetSite ((id ∘ f) ∘ α)) (f p) (three (f R) (f x) (f U)) bound)
        ≤ 86+4*depth bound := by unfold tr; exact Line.Ground.depth_bound ..
    have t' : depth bound ≤ 100 := by decide
    change max (max Force.K (price (P.imp
      (tr (targetSite ((id ∘ f) ∘ α)) (f p) (three (f R) (f x) (f U)) bound)))) Force.K ≤ Force.K
    simp only [price,depth,Force.K]
    omega

end Cross

theorem ofComparison {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (paid : Payment (Funded.inputs ps)) (h : Cross.Comparison (Funded.inputs ps)) :
    Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofAction run (h.action paid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
