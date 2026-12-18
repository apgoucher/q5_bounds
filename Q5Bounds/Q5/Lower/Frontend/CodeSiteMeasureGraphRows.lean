import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph

/-! # Rows of the trace for arbitrary old input names

A forced membership admits an active child at a strengthening. The
literal row there supplies a graph entry. Equality transfer and
congruence carry it back to the chosen input and image names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open Atoms.EqLogic (carryEq)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open Foundation (carryMem)
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

/-- An active child has a literal row, without refining the condition. -/
def OnActive (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d}, Force.extend f Γ Δ →
    ∀ p a, Pf Δ (Force.valid (targetSite (f ∘ α)) p) 512 →
      Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) p a (f U)) 512 →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ b, Pf Ξ (.mem (g a) (g (f S))) T → Pf Ξ (entry (g (f (α 5))) (g a) b) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) (g a)) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) b) T →
        Pf Ξ (tr (targetSite (g ∘ f ∘ α)) (g p) (three (g (f G)) (g a) b)
          (entry 0 1 2)) (30*T) → Pf Ξ .bot d) → Pf Δ .bot (max d (40*T) + 12*T)

private theorem asRow {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ i) (σ j) (σ g)) Collection.row := by
  change tr w p σ (rename (three i j g) Collection.row) = _
  rw [Force.trRename,SetArithmetic.three_map]

variable {a b : Fin n}

private theorem byNames {w : Force.Site n} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (ng : Pf Γ (named w G) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (xa : Pf Γ (eqAt w p x a) 512) (yb : Pf Γ (eqAt w p y b) (270*T))
    (row : Pf Γ (tr w p (three G a b) (entry 0 1 2)) (30*T)) :
    Pf Γ (tr w p (three G x y) (entry 0 1 2)) (272*T) := by
  rw [asRow] at row ⊢
  let P := eqAt w p y b
  have i := Force.addContext Γ P
  have rel := Collection.relate (A.map i) (carryValid i v) (carry i nx) (carry i ny)
    (carry i ng) (carry i na) (carry i nb) (pad (carryEq i xa) (by decide))
    (get List.mem_cons_self)
  have out := Collection.changeSlots (A.map i) (carryValid i v) rel.flip
    (by decide) (Order.extra P row)
  have small : Pf (P::Γ) (tr w p (three x y G) Collection.row) (33*T) :=
    pad out (by decide)
  apply (yb.cut small).enlarge _ (by decide)
  have l := Atoms.EqLogic.eqDepth w p y b
  have r : depth (tr w p (three x y G) Collection.row) ≤ 86 + 4 * depth Collection.row := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have h : depth Collection.row ≤ 100 := by decide
  simp only [price,depth,K]
  omega

private theorem atMember (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S) (literal : OnActive Γ α S U G)
    (live : Pf Γ (named (targetSite α) G) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) 512)
    (sx : Pf Γ (.mem x S) T) (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T) (xy : Pf Γ (entry (α 5) x y) T)
    (hx : Pf Γ (memAt (targetSite α) p x U) (280*T)) :
    Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (290*T) := by
  have A := Listing.basis e
  refine pad (Decide.smallStable A.order vp (by decide)
    (Decide.belowI (d:=289*T) (by decide) ?_)) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=288*T) (carryMem i hx) vq qp ?_) (by decide)
  intro k Ξ g j r a vr rq act xa
  have ij := comp i j
  have C := A.map ij
  have vq' := carryValid j vq
  have qp' := carryEdge j qp
  have rp := Force.join C.order (pad (carryValid ij vp) (by decide))
    (pad vq' (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad qp' (by decide))
  have link := Foundation.chain C (validAt (comp e ij)) (pad (carryValid ij vp) (by decide))
    (pad vr (by decide)) rp (carryEdge ij pin)
  refine pad (literal (d:=274*T) ij r a vr act ?_) (by decide)
  intro l Θ u o b sa ab na nb row
  have io := comp ij o
  have v := carryValid o vr
  have link' := carryEdge o link
  have xa' := carryEq o xa
  have yb := jump.eq io (u r) (u (g (f x))) (u a) (u (g (f y))) b (pad v (by decide))
    (pad link' (by decide)) (carry io sx) sa (carry io xy) ab
    (pad xa' (by decide))
  have result := byNames (A.map io) v (pad (carry io live) (by decide))
    (carry io nx) (carry io ny) na nb xa' yb row
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  have rq' := carryEdge o rq
  exact pad (Decide.contradict (by decide) v rq' neg result) (by decide)

theorem OnActive.rows (literal : OnActive Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S) (live : Pf Γ (named (targetSite α) G) 512) :
    TraceRows Γ α S U G := by
  intro m Δ f i p x y vp pin sx nx ny xy hx
  let P := Force.valid (targetSite (f ∘ α)) p
  let Q := edge (targetSite (f ∘ α)) p (f (α 13))
  have j := Force.addContext Δ P
  have k := Force.addContext (P::Δ) Q
  have a := comp j k
  have b := comp i a
  have out := atMember (G:=f G) (p:=p) (x:=x) (y:=y) (comp e b) (jump.map b)
    (U:=f U) (fun l => literal (comp b l)) (carry b live)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (carry a sx) (carry a nx) (carry a ny) (carry a xy) (carryMem a hx)
  exact pad ((out.inlineProof (Order.extra P pin)).inlineProof vp) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
