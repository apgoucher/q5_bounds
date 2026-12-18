import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinRelations

/-! # Closing the signed graph action in the original scope

The two fresh slots name an arbitrary early condition and its image.
Construction of the two evaluation sets is required in this context
before assuming either forcing test. No names for those sets occur
in the action subsequently supplied to backwardGraph or forwardGraph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

def linked (Γ : List (HF.Formula n)) (E : Site n) (e : Fin n) :=
  entry e.succ.succ 1 0 :: valid (E.map twoMore) 1 ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)

def atImages (E F : Site n) (e : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  evaluated (E.map twoMore) (F.map twoMore) (twoMore e) 1 0
    (twoMore ∘ σ) (twoMore ∘ τ) a

theorem Registry.actionOfEvaluated (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1)
    (sets : Pf (linked Γ E e) (atImages E F e σ τ a) h) :
    Pf Γ (action E F e σ τ a) (h+185) := by
  let Δ := tr (E.map twoMore) 1 (twoMore ∘ σ) a :: linked Γ E e
  have i : Force.extend twoMore Γ Δ := by
    intro u m
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem m))))
  have im : Pf Δ (entry (twoMore e) (twoMore E.carrier) (twoMore F.carrier)) h := carry i car
  have pair : Pf Δ (atImages E F e σ τ a) h := sets.weaken (fun _ m => .tail _ m)
  have yes : Pf Δ (tr (E.map twoMore) 1 (twoMore ∘ σ) a) 0 := Force.get List.mem_cons_self
  unfold atImages at pair
  have t := (g.map i).useEvaluated (E:=E.map twoMore) (F:=F.map twoMore)
    (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) (d:=1) (y:=0) large im sm pair yes
  have d := actionDepth E F e σ τ a
  apply t.impI.impI.impI.allI.allI.enlarge
  · simp only [price,K,action,depth] at d ⊢
    omega
  · exact le_rfl

theorem actionAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (R S : Fin n) (large : T+635 ≤ h) (sm : depth a ≤ 2^220+1)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a) h) :
    Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) (h+185) :=
  ((registryAt _).map i).actionOfEvaluated (E:=sourceSite α R S) (F:=targetSite α)
    (le_trans (by decide) large)
    (Force.pad (carrierImage i) large) sm sets

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
