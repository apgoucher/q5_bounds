import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlicePure

/-! # Forcing a slice receipt from two equations and three graph rows -/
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

open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

def slots (J s a b : Fin n) : Fin 4 → Fin n := Fin.cases J (three s a b)

theorem slotsMap (f : Fin n → Fin m) (J s a b : Fin n) :
    f ∘ slots J s a b = slots (f J) (f s) (f a) (f b) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))

theorem atRows {h : Nat} (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (room : 2*T ≤ h)
    (nc : Pf Γ (named w c) T) (nJ : Pf Γ (named w J) T) (ns : Pf Γ (named w s) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (nc' : Pf Γ (named w c') T) (na' : Pf Γ (named w a') T) (nb' : Pf Γ (named w b') T)
    (fn : Pf Γ (tr w p (fun _ => J) (functional (0 : Fin 1))) h)
    (chosen : Pf Γ (tr w p (three J c c') (entry 0 1 2)) h)
    (left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) h)
    (right : Pf Γ (tr w p (three J b b') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (three c a b) (equation z 0 1 2)) h)
    (image : Pf Γ (tr w p (three c' a' b') (equation z 0 1 2)) h) :
    Pf Γ (tr w p (Fin.cases c (slots J s a b)) (receipt z 1 2 3 4 0)) (h+3600) := by
  let σ : Fin 8 → Fin n :=
    Fin.cases c (Fin.cases J (Fin.cases s (Fin.cases a (Fin.cases b (three c' a' b')))))
  have env : Bundle.Ready Γ w p σ (tests z) h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nc (Fin.cases nJ (Fin.cases ns (Fin.cases na
      (Fin.cases nb (Fin.cases nc' (Fin.cases na' (fun _ => nb')))))))⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · rw [show functional (1 : Fin 8) = rename (fun _ => 1) (functional (0 : Fin 1))
        from rfl,Force.trRename]
      exact fn
    · rw [show entry (1 : Fin 8) 0 5 = rename (three 1 0 5) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact chosen
    · rw [show entry (1 : Fin 8) 3 6 = rename (three 1 3 6) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show entry (1 : Fin 8) 4 7 = rename (three 1 4 7) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [show equation z (0 : Fin 8) 3 4 = rename (three 0 3 4) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact law
    · rw [show equation z (5 : Fin 8) 6 7 = rename (three 5 6 7) (equation z 0 1 2)
        from by cases z <;> rfl,Force.trRename,SetArithmetic.three_map]
      exact image
  have out := env.force (evaluate z) le_rfl (smallTests z) laws room
  rw [show receipt z (1 : Fin 8) 2 3 4 0 =
    rename (Fin.cases 0 (slots 1 2 3 4)) (receipt z 1 2 3 4 0) from
      by rw [mapReceipt]; rfl,Force.trRename,
    show σ ∘ Fin.cases 0 (slots 1 2 3 4) = Fin.cases c (slots J s a b) from
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))] at out
  exact out

end Slices
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
