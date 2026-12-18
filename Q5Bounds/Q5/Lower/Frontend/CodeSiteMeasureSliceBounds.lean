import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFrozen

/-! # Keeping all three arguments of a slice in the graph domain -/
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
open private Measure.Seed.parts from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open Atoms.EqLogic (memAt)
attribute [local irreducible] memAt

theorem fromFrozen (vq : Pf Γ (Force.valid w q) 512)
    (h : Pf Γ (Select.frozen w c (args a b a a) (test z)) 0) :
    Pf Γ (tr w q (three c a b) (equation z 0 1 2)) 515 := by
  have v := Select.frozenAt ((small _ (funded z)).trans (by decide)) h
    (Force.sameContext Γ) vq
  rw [show equation z (0 : Fin 3) 1 2 =
    rename (Fin.cases 0 (args 1 2 1 1)) (.all (Select.iffAt (test z))) from
      by cases z <;> rfl,Force.trRename,
    show three c a b ∘ Fin.cases 0 (args 1 2 1 1) =
      Fin.cases c (args a b a a) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact v

private def bounds (z : Slice) : List (HF.Formula 4) :=
  [equation z 0 1 2, subset 1 3]

private theorem sub (z : Slice) : Pr (bounds z) (subset 0 3) 106 := by
  have law : Pr (bounds z) (equation z 0 1 2) 24 := take List.mem_cons_self
  have h : Pr (bounds z) (subset 1 3) 0 := take (.tail _ List.mem_cons_self)
  exact subTrans (Measure.Seed.parts law).1 h

theorem subsetDomain {D : Fin n} (laws : Force.Laws Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (nc : Pf Γ (named w c) 512) (na : Pf Γ (named w a) 512)
    (nb : Pf Γ (named w b) 512) (nD : Pf Γ (named w D) T)
    (law : Pf Γ (tr w q (three c a b) (equation z 0 1 2)) 515)
    (h : Pf Γ (tr w q (two a D) (subset 0 1)) (2*T)) :
    Pf Γ (tr w q (two c D) (subset 0 1)) (3*T) := by
  let σ : Fin 4 → Fin n := Fin.cases c (three a b D)
  have env : Bundle.Ready Γ w q σ (bounds z) (2*T) := by
    refine ⟨⟨fun t m => ?_⟩,pad vq (by decide),Fin.cases (pad nc (by decide))
      (Fin.cases (pad na (by decide)) (Fin.cases (pad nb (by decide)) (fun _ => nD)))⟩
    simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · rw [show equation z (0 : Fin 4) 1 2 = rename (three 0 1 2) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact pad law (by decide)
    · rw [show subset (1 : Fin 4) 3 = rename (two 1 3) (subset 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact h
  have sm : ∀ r ∈ bounds z, depth r ≤ 2^220 := by
    simp only [bounds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    cases z <;> decide +kernel
  have result := env.force (sub z) le_rfl sm laws le_rfl
  rw [show subset (0 : Fin 4) 3 = rename (two 0 3) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at result
  exact pad result (by decide)

theorem boundRight (h : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (nb : Pf Γ (named (targetSite α) b) 512)
    (ok : Pf Γ (tr (targetSite α) q (three (ρ 4) (ρ 2) b) (allowed z 0 1 2)) (2*T)) :
    Pf Γ (memAt (targetSite α) q b (t 5)) (56*T) := by
  cases z with
  | meet | complement =>
    change Pf Γ (tr _ q _ (rename (two 2 0) (subset 0 1))) _ at ok
    rw [Force.trRename,SetArithmetic.two_map] at ok
    exact pad (h.subsetFifth vq qp nb (pad ok (by decide))) (by decide)
  | cone =>
    change Pf Γ (tr _ q _ (.mem 2 1)) _ at ok
    rw [Listing.atomicAt] at ok
    refine pad (h.head.memberLast vq (pad qp (by decide)) (pad nb (by decide)) ?_) (by decide)
    rw [h.slot]
    exact ok

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
