import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeSend

/-! # Sending the equation at the three literal images -/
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

open Collection.Cross (downAll downAnd downImp downMem upMem upAnd upNot downNot)

theorem equationDepth (z : Slice) : depth (equation z (0 : Fin 3) 1 2) ≤ 99 := by
  cases z <;> decide +kernel

private theorem downLiteral (z : Slice) : Down (literal z (0 : Fin 4) 3) (9*T) := by
  cases z with
  | meet => exact Down.raise (downMem 0 3) (by decide)
  | cone => exact Down.raise (downMem 3 0) (by decide)
  | complement => exact Down.raise (downNot (upMem 0 3) (by decide)) (by decide)

private theorem upLiteral (z : Slice) : Up (literal z (0 : Fin 4) 3) (9*T) := by
  cases z with
  | meet => exact Up.raise (upMem 0 3) (by decide)
  | cone => exact Up.raise (upMem 3 0) (by decide)
  | complement => exact Up.raise (upNot (downMem 0 3) (by decide)) (by decide)

theorem downEquation (z : Slice) : Down (equation z (0 : Fin 3) 1 2) (12*T) := by
  exact Down.raise (Collection.Cross.downAll (downAnd
    (downImp (upMem 0 1) (downAnd (downMem 0 2) (downLiteral z) (by cases z <;> decide))
      (by cases z <;> decide))
    (downImp (upAnd (upMem 0 2) (upLiteral z) (by cases z <;> decide)) (downMem 0 1)
      (by cases z <;> decide)) (by cases z <;> decide))
    (by cases z <;> decide)) (by decide)

theorem afterRefinement (h : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (payment : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nc : Pf Γ (named (targetSite α) c) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (law : Pf Γ (tr (targetSite α) q (three c a b) (equation z 0 1 2)) 515)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rq : Pf Γ (edge (targetSite α) r q) (T+5))
    (chosen : RowAt Γ α S (ρ 5) r c x c') (left : RowAt Γ α S (ρ 5) r a y a')
    (right : RowAt Γ α S (ρ 5) r b i b') :
    Pf Γ (tr (targetSite α) r (Fin.cases c (slots (ρ 5) (ρ 6) a b))
      (receipt z 1 2 3 4 0)) (314*T) := by
  have A := Listing.basis h.frame.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  have w := pad vr (show 512 ≤ T by decide)
  have rp := Foundation.chain A h.frame.ready.live v w rq qp
  have f := Force.down A.order (by decide +kernel) h.frame.ready.live v
    (pad qp (by decide)) h.graph.fn
  have fn := Force.down A.order (by decide +kernel) v w rq f
  have atR := Force.down A.order ((equationDepth z).trans (by decide)) v w rq law
  have hR : Pf Γ (tr (targetSite α) r (three c a b) (equation z 0 1 2)) (70*T) :=
    pad atR (by cases z <;> decide)
  have sent := h.sendThree run rooms payment vr (pad rp (by decide)) nc na nb chosen left right
    (equationDepth z) (downEquation z) (by decide) hR
  have eq := ForcedUnique.equalities (h:=313*T) A h.frame.head.un.closure w (by decide)
  have out := atRows (z:=z) (c:=c) (J:=ρ 5) (s:=ρ 6) (a:=a) (b:=b)
    A.order eq w (by decide)
    (pad nc (by decide)) (h.frame.ready.names 5) (h.frame.ready.names 6)
    (pad na (by decide)) (pad nb (by decide)) chosen.image left.image right.image
    (pad fn (by decide +kernel)) (pad chosen.row (by decide)) (pad left.row (by decide))
    (pad right.row (by decide)) (pad hR (by decide)) (pad sent (by decide))
  exact pad out (by decide)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
