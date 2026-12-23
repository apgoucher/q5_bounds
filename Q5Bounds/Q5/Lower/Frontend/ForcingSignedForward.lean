import Q5Bounds.Q5.Lower.Frontend.ForcingCrossEdge
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut

/-! # The positive sign at the actual cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open GraphKit.Orders (cutF)
open Measure.Pinned (sourceSite targetSite actionAt forwardGraph atImages linked)
open Prepared.Bearing
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem forwardCuts {A B C G : HF.Formula n} {h : Nat}
    (p : depth A ≤ 430) (q : depth B ≤ 430) (r : depth C = 0)
    (u : depth G ≤ 86+4*2^220) (pay : 2*T ≤ h)
    (a : Pf Γ A T) (b : Pf Γ B (T+48)) (c : Pf Γ C (2*T))
    (z : Pf (C :: B :: A :: Γ) G (h+65)) : Pf Γ G (h+74) := by
  apply (a.cut ((extra A b).cut ((extra B (extra A c)).cut z))).enlarge _ (by omega)
  simp only [price,K,depth]
  omega

theorem forwardOfImages {k h l : Nat} {S x c : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ) (col : Atoms.Equation.Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : k+192 ≤ h) (high : 2*T ≤ h)
    (yes : Pf Γ (Force.tr (sourceSite α R S) c σ a) h) :
    Pf Γ (Force.tr (targetSite α) x τ a) (h+74) := by
  let A := Order.describes carrierF (α 3) (α 9)
  let B := Order.describes edgeF R (α 9)
  let C := HF.Formula.mem c (α 3)
  let Ξ := C :: B :: A :: Γ
  have car : Pf Γ A T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have w : ∀ X ∈ Γ, X ∈ Ξ := fun _ m => .tail _ (.tail _ (.tail _ m))
  have j : Force.extend α (head Ω) Ξ := fun _ m => w _ (i _ m)
  have early := earlyPreorder (R:=R) j (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) S
  have cc := Force.ap (early.refl c) (get (d:=0) List.mem_cons_self)
  have f := crossUp (R:=R) (y:=c) j (get (.tail _ List.mem_cons_self)) (vq.weaken w)
    (cut.weaken w) (get List.mem_cons_self) (Force.pad cc (by decide))
  have pos := actionAt i R S (a:=a) room (by omega) sets
  have out := forwardGraph (q:=x) (c:=c) (σ:=σ) (τ:=τ) (a:=a) j
    (setupSite (collectionAtHead col)) R S (vq.weaken w) (qp.weaken w)
    (get List.mem_cons_self) (Force.pad f high) (pos.weaken w) sm (by omega) high (yes.weaken w)
  have p : depth A ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have q : depth B ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have u : depth (Force.tr (targetSite α) x τ a) ≤ 86+4*depth a :=
    Line.Ground.depth_bound a x (α 14) (α 15) (α 16) τ
  exact forwardCuts p q (show depth C = 0 from rfl)
    (u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 86)) high car desc (validCutAt i vq cut) out

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
