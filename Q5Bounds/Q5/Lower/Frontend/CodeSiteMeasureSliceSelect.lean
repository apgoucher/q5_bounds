import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceSend

/-! # Opening the frozen slice below a denial of every receipt -/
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

open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.Support.Pick.argsLive from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen

def denial (z : Slice) : HF.Formula 4 :=
  .all (.imp (receipt z 1 2 3 4 0) .bot)

private theorem receiptDepth (z : Slice) : depth (receipt z (1 : Fin 5) 2 3 4 0) ≤ 1000 := by
  cases z <;> decide +kernel

private theorem chosen (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T))
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 5) (ρ 6) a b) (denial z)) 512)
    (nc : Pf Γ (named (targetSite α) c) 512)
    (law : Pf Γ (tr (targetSite α) q (three c a b) (equation z 0 1 2)) 515) :
    Pf Γ .bot (315*T) := by
  have A := Listing.basis h.frame.head.origin
  have cd := subsetDomain A.order vq nc na nb (h.frame.ready.names 4) law sub
  have mc := h.frame.subsetFifth vq qp nc cd
  have ma := h.frame.subsetFifth vq qp na (pad sub (by decide))
  have mb := boundRight h.frame vq qp nb ok
  refine pad (h.withThree (d:=314*T+10) vq qp nc na nb (pad mc (by decide)) (pad ma (by decide))
    mb ?_) (by decide)
  intro m Δ f e r x y i c' a' b' vr rq chosen left right
  have law' := carryTr e law
  have no' := carryTr e no
  rw [SetArithmetic.three_map] at law'
  rw [slotsMap] at no'
  have yes := afterRefinement (h.map e) run rooms payment (carryValid e vq) (carryEdge e qp)
    (carry e nc) (carry e na) (carry e nb) law' vr rq chosen left right
  exact Decide.forbid (receiptDepth z) no' (carry e nc) vr rq yes

theorem select (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (paid : ∀ t ∈ filters, t ∈ ps)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (2*T))
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T))
    (no : Pf Γ (tr (targetSite α) q (slots (ρ 5) (ρ 6) a b) (denial z)) 512) :
    Pf Γ .bot (316*T) := by
  refine pad (h.withFrozen (d:=315*T) (paid _ (funded z)) (small _ (funded z))
    (args a b a a) (Measure.Seed.Support.Pick.argsLive na nb na na) ?_) (by decide)
  intro m Δ f e c nc law
  have ad := carryTr e sub
  have yes := carryTr e ok
  have neg := carryTr e no
  rw [SetArithmetic.two_map] at ad
  rw [SetArithmetic.three_map] at yes
  rw [slotsMap] at neg
  rw [argsMap] at law
  exact chosen (h.map e) run rooms payment (carryValid e vq) (carryEdge e qp) (carry e na)
    (carry e nb) ad yes neg nc (fromFrozen (carryValid e vq) law)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
