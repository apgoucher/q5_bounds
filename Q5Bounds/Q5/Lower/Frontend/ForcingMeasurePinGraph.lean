import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents

/-! # The graph supplies both carrier obligations of the pin proof

Specialize the membership clause at the arbitrary linked condition and
the two actual carriers. This yields the forward validity premise. The
same carrier entry gives the witness needed for the reverse direction.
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

theorem Registry.member (g : Registry Γ e)
    (xy : Pf Γ (entry e x y) h) (uv : Pf Γ (entry e u v) h) (xu : Pf Γ (.mem x u) h) :
    Pf Γ (.mem y v) (max 560 h + 74) := by
  have m : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  exact g.send (P:=.mem 0 1) (x:=x) (y:=y) (u:=u) (v:=v)
    (List.mem_append_right _ m) (by decide) xy uv xu

theorem Registry.carrier (g : Registry Γ e)
    (im : Pf Γ (entry e E.carrier F.carrier) h) :
    Pf Γ (carrierLaw E F e) (max 560 h + 86) := by
  let Δ := entry e.succ.succ 1 0 :: HF.Formula.mem 1 E.carrier.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro a h
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem h)))
  have xy : Pf Δ (entry e.succ.succ 1 0) h := Force.get List.mem_cons_self
  have xu : Pf Δ (.mem 1 E.carrier.succ.succ) h := Force.get (.tail _ List.mem_cons_self)
  have uv : Pf Δ (entry e.succ.succ E.carrier.succ.succ F.carrier.succ.succ) h := carry i im
  have t := (g.map i).member xy uv xu
  have size : depth (entry e.succ.succ 1 0) = 24 := rfl
  apply t.impI.impI.allI.allI.enlarge
  · simp only [price,depth,size,K]
    omega
  · exact le_rfl

theorem carrierLawAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (R S : Fin n) :
    Pf Γ (carrierLaw (sourceSite α R S) (targetSite α) (α 5)) (T+721) :=
  ((registryAt _).map i).carrier (E:=sourceSite α R S) (F:=targetSite α) (carrierImage i)

/-- The refreshed graph alone gives the membership transfer for any
linked argument of the two name domains. -/
theorem namedAt (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (s : Pf Γ (binary NameTests.nameSet z (α 9)) projected)
    (xy : Pf Γ (entry (α 5) x y) T) (xz : Pf Γ (.mem x z) T) :
    Pf Γ (named (targetSite α) y) (T+709) :=
  ((registryAt _).map i).member (Force.pad xy (by decide : T ≤ T+635))
    (namesImage i s) (Force.pad xz (by decide))

/-- At the same site as backwardSaved, eliminate the input specifying
the image of the early carrier. -/
theorem backwardGraph {k : Nat} (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (info : SiteInfo (setupTheory Ω)) (R S : Fin n) (early : Laws Γ (sourceSite α R S))
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (meet : Pf Γ (liftLaw (sourceSite α R S) (targetSite α) q c) k)
    (signed : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ (N a)) k)
    (sm : depth a ≤ 2^220) (cost : k+7 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (targetSite α) q τ a) h) :
    Pf Γ (tr (sourceSite α R S) c σ a) (h+119) :=
  backwardAt i info R S early vq qp vc (carrierImage i) (le_trans (by decide) large)
    (Refine.ofLaw meet (by omega) large)
    (Moves.ofAction signed (by simp only [depth]; omega) cost large) sm large yes

/-- Both the carrier entry and the preservation test have been discharged
before the positive transport is applied. -/
theorem forwardGraph {k : Nat} (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (info : SiteInfo (setupTheory Ω)) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (pos : Pf Γ (action (sourceSite α R S) (targetSite α) (α 5) σ τ a) k)
    (sm : depth a ≤ 2^220) (cost : k+7 ≤ h) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) :=
  forwardAt i info R S vq qp vc qc (carrierImage i) (le_trans (by decide) large)
    (Preserves.ofLaw (carrierLawAt i R S) (le_trans (by decide) large) large)
    (Moves.ofAction pos (by omega) cost large) sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
