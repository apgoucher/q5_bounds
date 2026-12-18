import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! # Evaluating an image equation at the seed -/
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

open Q5Bounds.Frontend.SetProof.Order (closed)

private theorem pointOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J a a') 0) (yes : Pr Γ (point J s a) 0) :
    Pr Γ (.mem a' s) 85 := by
  let P := andF (entry J.succ a.succ 0) (.mem 0 s.succ)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have f : Pr Θ (functional J.succ) 0 := move e fn
  have r : Pr Θ (entry J.succ a.succ a'.succ) 0 := move e row
  have t : Pr Θ P 0 := take List.mem_cons_self
  have use : Pr Θ (.imp (entry J.succ a.succ 0)
      (.imp (entry J.succ a.succ a'.succ) (.eq 0 a'.succ))) 6 :=
    specialize (specialize (specialize f a.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) a'.succ (of_decide_eq_true rfl)
  have same := ap (ap use (t.left (of_decide_eq_true rfl))) r
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have mem := ap (Order.AtRank.mem (by decide) (eq.map e) same id)
    (t.right (of_decide_eq_true rfl))
  have found : Pr Γ (ex P) 0 := yes
  exact found.exE (q:=.mem a' s) mem (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem rowHit (row : Pr Γ (entry J a a') 0) (mem : Pr Γ (.mem s a') d) :
    Pr Γ (hit J s a) (d+36) := by
  let P := andF (entry J.succ a.succ 0) (.mem s.succ 0)
  have pair := row.andI mem (of_decide_eq_true rfl)
  exact Measure.pad (Deriv.exI (p:=P) a' pair (of_decide_eq_true rfl)) (by omega)

private theorem literalOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J b b') 0) (yes : Pr Γ (value z J s b) 0) :
    Pr Γ (literal z s b') 85 := by
  cases z with
  | meet => exact hitOnRow eq fn row yes
  | cone => exact pointOnRow eq fn row yes
  | complement =>
    let Θ := HF.Formula.mem s b' :: Γ
    have t : Pr Θ (.mem s b') 0 := take List.mem_cons_self
    have no : Pr Θ (notF (hit J s b)) 0 := yes.weaken (fun _ i => .tail _ i)
    have absurd := ap no (rowHit (row.weaken (fun _ i => .tail _ i)) t)
    exact absurd.impI.enlarge (by measure_bound) (by decide)

private theorem pickMember (law : Pr Γ (equation z c' a' b') 0)
    (source : Pr Γ (.mem s a') 85) (guard : Pr Γ (literal z s b') 85) :
    Pr Γ (.mem s c') 110 := by
  have h : Pr Γ (both (.mem s c') (andF (.mem s a') (literal z s b'))) 2 := by
    have v := specialize law s (by cases z <;> measure_bound)
    cases z <;> exact v
  exact ap (h.right (by cases z <;> measure_bound))
    (source.andI guard (by cases z <;> measure_bound))

/-- Slots are C, J, s, A, B, C′, A′ and B′. -/
def tests (z : Slice) : List (HF.Formula 8) :=
  [closed 8 Order.eqRefl, closed 8 Order.eqSymm, closed 8 Order.eqTrans, closed 8 Order.eqMem,
   functional 1, entry 1 0 5, entry 1 3 6, entry 1 4 7,
   equation z 0 3 4, equation z 5 6 7]

theorem smallTests (z : Slice) : ∀ q ∈ tests z, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  cases z <;> decide +kernel

theorem evaluate (z : Slice) : Pr (tests z) (receipt z 1 2 3 4 0) 180 := by
  let Θ := value z (1 : Fin 8) 2 4 :: hit 1 2 3 :: tests z
  have inΘ : ∀ p ∈ tests z, p ∈ Θ := fun _ t => .tail _ (.tail _ t)
  have eq : Order.EqEnv Θ :=
    ⟨inΘ _ (List.get_mem (tests z) (0 : Fin 10)),inΘ _ (List.get_mem (tests z) (1 : Fin 10)),
      inΘ _ (List.get_mem (tests z) (2 : Fin 10)),inΘ _ (List.get_mem (tests z) (3 : Fin 10))⟩
  have fn : Pr Θ (functional 1) 0 := take (inΘ _ (List.get_mem (tests z) (4 : Fin 10)))
  have left := hitOnRow (a:=3) (a':=6) (s:=2) eq fn
    (take (inΘ _ (List.get_mem (tests z) (6 : Fin 10))))
    (take (.tail _ List.mem_cons_self))
  have right := literalOnRow (z:=z) (b:=4) (b':=7) (s:=2) eq fn
    (take (inΘ _ (List.get_mem (tests z) (7 : Fin 10)))) (take List.mem_cons_self)
  have h := pickMember (c':=5)
    (take (inΘ _ (List.get_mem (tests z) (9 : Fin 10)))) left right
  have yes := rowHit (J:=1) (a:=0)
    (take (inΘ _ (List.get_mem (tests z) (5 : Fin 10)))) h
  have implication : Pr (tests z) (.imp (hit 1 2 3) (.imp (value z 1 2 4) (hit 1 2 0))) 156 :=
    yes.impI.impI.enlarge (by cases z <;> measure_bound) (by decide)
  have law : Pr (tests z) (equation z 0 3 4) 0 := take (List.get_mem (tests z) (8 : Fin 10))
  exact law.andI implication (by cases z <;> measure_bound)

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
