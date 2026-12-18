import Q5Bounds.Q5.Lower.Frontend.CodeChainInstances
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierInputs

/-! # Three explicit closed instances for all the active-child inductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)

open AtomicInduction
open Force (progressSite progressSlots)
open Line.Ground (invariantF depth_induction)
variable {Ω : List (HF.Formula 1)} {r n m : Nat} {u : HF.Formula (r+1)}

def ordinaryInput (u : HF.Formula (r+1)) :=
  closedAtInput (close (inductionF (box (box u))))

def rowTest := onNames progressSite progressSlots (invariantF Line.acceptable)

def augment (Ω : List (HF.Formula 1)) :=
  ordinaryInput (atomic reflexiveTest Atoms.site) ::
  ordinaryInput (atomic transitiveTest Atoms.site) ::
  ordinaryInput rowTest :: Ω

theorem twice (a : depth u ≤ 2^250) : depth (box (box u)) ≤ 2^251 := by
  have s := boxDepth u
  have t := boxDepth (box u)
  omega

theorem atomicSize (A : Predicate) : depth (atomic A Atoms.site) ≤ 2^250 :=
  (A.small _ _).trans (by decide)

theorem rowSize : depth rowTest ≤ 2^250 := by
  apply Nat.le_trans _ (by decide : 2^249 ≤ 2^250)
  exact claimDepth _ _ _ _ invariantDepth

private theorem siteAt {p : HF.Formula 0} (h : closedAtInput p ∈ Ω) :
    Order.closed 12 p ∈ atSite Ω := by
  have a := List.mem_map_of_mem (f:=rename (fun _ : Fin 1 => Fin.last 11)) h
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => Fin.last 11) ∘
    (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext (fun i => i.elim0)] at a
  exact .tail _ a

private theorem extendClosed {p : HF.Formula 0} {Γ : List (HF.Formula n)}
    (f : Fin n → Fin m) (h : Order.closed n p ∈ Γ) :
    Order.closed m p ∈ Γ.map (rename f) := by
  have a := List.mem_map_of_mem (f:=rename f) h
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) =
    Fin.elim0 from funext (fun i => i.elim0)] at a
  exact a

private theorem atomAt (A : Predicate) (e : Order.EqEnv (atSite Ω))
    (h : ordinaryInput (atomic A Atoms.site) ∈ Ω) :
    Pf (Atoms.context Ω) (instanceFor A Atoms.site) (2^243) := by
  apply atomicProof A (e.map (f:=Atoms.old) (fun _ i => List.mem_map_of_mem i))
  refine reopen ?_ (by decide) (extendClosed Atoms.old (siteAt h))
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice (atomicSize A)) 5) (by decide)

private theorem rowAt {φ : HF.Formula 6} (sm : depth φ ≤ F)
    (e : Order.EqEnv (atSite Ω))
    (h : ordinaryInput (onNames progressSite progressSlots φ) ∈ Ω) :
    Pf (atSite Ω) (rule progressSite progressSlots φ) D := by
  have a : depth (onNames progressSite progressSlots φ) ≤ 2^250 :=
    (claimDepth _ _ _ _ sm).trans (by decide)
  apply nameProof e sm
  refine reopen ?_ (by decide) (extendClosed Fin.succ (siteAt h))
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice a) 5) (by decide)

private theorem insert (b : Background Ω) (a : r ≤ 32) (sm : depth u ≤ 2^250) :
    Background (ordinaryInput u :: Ω) :=
  b.consClosed (ordinary _ a (twice sm)) le_rfl le_rfl

theorem augmentBackground (b : Background Ω) : Background (augment Ω) :=
  insert (insert (insert b (by decide) rowSize) (by decide) (atomicSize transitiveTest))
    (by decide) (atomicSize reflexiveTest)

theorem allInputs (Ω : List (HF.Formula 1)) : InductionInputs (inputTheory (augment Ω)) := by
  have e : Order.EqEnv (atSite (inputTheory (augment Ω))) :=
    ((inputEquality (augment Ω)).atBase 11).push _
  exact ⟨atomAt _ e (inputKept List.mem_cons_self),
    atomAt _ e (inputKept (.tail _ List.mem_cons_self)),
    rowAt invariantDepth e (inputKept (.tail _ (.tail _ List.mem_cons_self)))⟩

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
