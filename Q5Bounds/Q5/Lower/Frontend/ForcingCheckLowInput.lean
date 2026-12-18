import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowTags
import Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-! # The check premise in the first-head argument with both order tables open -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g x t y z v : Fin n}

open Q5Bounds.Q5
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open GraphKit (ambient)
open Source.Forcing.Realize (goodHead)
open ForcedFinish.Link (guardedScope liftInto)
open ForcedFinish.Link.Accept.Natural (shift)
open ScopeTransfer (slots)
variable {F : Ctx} {Λ : Assumptions F} {d h : Nat}

theorem atClosed (x : Fin n)
    (r : Order.closed n allChecks ∈ Γ) : Pf Γ (available x) 2 := by
  have p := Foundation.reopenAt (p:=predicate) (fun _ => x)
    (by have := predicateDepth; omega) r
  rw [predicate,renAvail] at p
  exact p

theorem checksOf {Γ : List (HF.Formula 3)} (r : Order.closed 3 allChecks ∈ Γ) :
    Pf Γ checks 10 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have a := atClosed 0 (DecoderArithmetic.Values.closedMap e r)
  let p := HF.Formula.mem 0 (3 : Fin 4)
  let q := GraphKit.Orders.coordinateF (0 : Fin 4)
  have b : Pf (q :: p :: Γ.map (rename Fin.succ)) (ex FirstHead.test) 2 :=
    Order.extra q (Order.extra p a)
  apply b.impI.impI.allI.enlarge _ le_rfl
  have s := checksDepth
  simp only [checks,price,K,p,q,depth] at s ⊢
  omega

theorem readChecks {σ : Fin 3 → Raw F} (live : ∀ i, Deduction Λ (guard (σ i)) K d)
    (a : Deduction Λ (ambient allChecks Fin.elim0) K h) :
    Deduction Λ (ambient checks σ) K (max d h + 10) := by
  have u : Supply Λ σ [Order.closed 3 allChecks] K (max d h) := by
    refine ⟨fun i => (live i).enlarge le_rfl (le_max_left ..),?_⟩
    intro p i
    obtain rfl := List.mem_singleton.mp i
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show σ ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
    exact a.enlarge le_rfl (le_max_right ..)
  rw [← Line.read_ambient]
  exact (checksOf List.mem_cons_self).transport le_rfl u
end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
