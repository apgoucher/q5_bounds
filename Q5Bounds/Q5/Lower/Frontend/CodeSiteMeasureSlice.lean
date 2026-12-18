import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSelect

/-! # The three slice tests on the chosen trace and seed -/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (notF)
open Force (edge carryValid carryEdge carryTr)
open Collection.Cross (Run ReadyRooms Up Down)
variable {a b c a' b' c' q r : Fin n} {z : Slice}
namespace Slices

open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

private theorem under (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) 512)
    (sub : Pf Γ (tr (targetSite α) p (two a (ρ 4)) (subset 0 1)) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) 512)
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rq : Pf Γ (edge (targetSite α) r q) 512)
    (no : Pf Γ (tr (targetSite α) r (slots (ρ 5) (ρ 6) a b) (denial z)) 512) :
    Pf Γ .bot (317*T) := by
  have A := Listing.basis h.frame.head.origin
  have rp := Collection.nextEdge A vq vr (pad vp (by decide)) rq qp
  have anchor := Foundation.chain A h.frame.ready.live (pad vp (by decide))
    (pad vr (by decide)) rp pin
  have ad := Force.down A.order (by decide) (pad vp (by decide)) (pad vr (by decide)) rp sub
  have arg := Force.down A.order (by cases z <;> decide) (pad vq (by decide))
    (pad vr (by decide)) (pad rq (by decide)) ok
  let P := edge (targetSite α) r (α 13)
  have e := Force.addContext Γ P
  have out := select (h.map e) paid run rooms payment (Order.extra P vr)
    (Force.get List.mem_cons_self) (Order.extra P na) (Order.extra P nb)
    (pad (Order.extra P ad) (by decide)) (pad (Order.extra P arg) (by cases z <;> decide))
    (Order.extra P no)
  exact (anchor.cut out).enlarge (of_decide_eq_true rfl) (by decide)

private def body (z : Slice) : HF.Formula 9 :=
  .imp (subset 1 6) (.imp (allowed z 6 4 0)
    (.imp (rename (slots 7 8 1 0) (denial z)) .bot))

private theorem bodyEq (z : Slice) :
    slice z (4 : Fin 7) 5 6 2 = .all (.all (body z)) := by
  rw [body,denial,rename,rename,mapReceipt]
  rfl

private theorem bodyDepth (z : Slice) : depth (.all (.all (body z))) ≤ 512 := by
  rw [← bodyEq]
  exact smallLaws 0 4 5 6 2 _ (by
    cases z with
    | meet => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (5 : Fin 8)
    | complement => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (6 : Fin 8)
    | cone => exact List.get_mem (Measure.Seed.laws (0 : Fin 7) 4 5 6 2) (7 : Fin 8))

private theorem atPair (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512) (z : Slice) :
    Pf Γ (tr (targetSite α) (α 13) (Fin.cases b (Fin.cases a ρ)) (body z)) (317*T+30) := by
  have sm := bodyDepth z
  simp only [body,depth] at sm
  unfold body
  refine Decide.belowI (d:=317*T+20) (by simp only [depth,Force.B]; omega) ?_
  intro m Δ f e p vp pin sub
  refine Decide.belowI (d:=317*T+10) (by simp only [depth,Force.B]; omega) ?_
  intro l Ξ g e' q vq qp ok
  refine Decide.belowI (d:=317*T) (by simp only [depth,Force.B]; omega) ?_
  intro k Ψ w e'' r vr rq no
  rw [Union.botAt]
  rw [show subset (1 : Fin 9) 6 = rename (two 1 6) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at sub
  rw [show allowed z (6 : Fin 9) 4 0 = rename (three 6 4 0) (allowed z 0 1 2)
    from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map] at ok
  rw [Force.trRename,slotsMap] at no
  let u := comp e' e''
  let all := comp e u
  have ad := carryTr u sub
  have arg := carryTr e'' ok
  rw [SetArithmetic.two_map] at ad
  rw [SetArithmetic.three_map] at arg
  exact under (z:=z) (a:=w (g (f a))) (b:=w (g (f b))) (h.map all) paid run rooms payment
    (carry all na) (carry all nb) (carryValid u vp) (carryEdge u pin) ad
    (carryValid e'' vq) (carryEdge e'' qp) arg vr rq no

theorem required (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (z : Slice) : Required ps (slice z 4 5 6 2) := by
  intro n Γ α W M L H t ρ j S u h
  rw [bodyEq]
  have sm := bodyDepth z
  refine pad (Decide.forallI (d:=317*T+36) (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f e a na
  refine Decide.forallI (d:=317*T+30) (by rw [depth] at sm; unfold Force.B; omega) ?_
  intro l Ξ g e' b nb
  rw [show g ∘ Fin.cases a (f ∘ ρ) = Fin.cases (g a) (g ∘ f ∘ ρ) from
    funext (fun v => Fin.cases rfl (fun _ => rfl) v)]
  exact atPair (a:=g a) (b:=b) (h.map (comp e e')) paid run rooms payment (carry e' na) nb z

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
