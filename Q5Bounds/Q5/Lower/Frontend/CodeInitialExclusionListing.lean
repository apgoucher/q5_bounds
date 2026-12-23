import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathLaws

/-! # Reducing the path response to a listing and prefix induction

The supplier may strengthen the condition before choosing the listing.
The generic construction chooses a name T at that condition for every
accepted row. It remains to verify the history and obtain legal moves
along its prefixes. The supplier also has the registrations for applying
the same construction at shorter lengths.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry)
open HeadForcing.Dependent (History)
open Decide.Graph (carryPair)
open GroundRules (Ready)

variable {n : Nat} {Γ : List (HF.Formula n)} {Φ : List (HF.Formula 7)}

def Finish (Γ : List (HF.Formula n)) (w : Site n) (q t η B X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y F S, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (Force.edge (w.map f) v (f q)) (2^249) →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ T, Allocated Ξ (w.map (g ∘ f)) (g (f t)) (g (f η)) (g v) (g Y) (g (f B)) (g F) (g S) T →
         Pf Ξ (History (w.map (g ∘ f)) (g v) (g (f t)) (g (f X)) T) (2^249) ∧
           Moves Ξ (w.map (g ∘ f)) (g v) (g (f η)) T (g (f X)) (g Y) (g (f B)) (g F) (g S)) →
      Pf Δ .bot (2^250+1300)

theorem finish {q t η C D B X : Fin n} (r : Ready Γ rules)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (A : Foundation.Data Γ ⟨C,D,q⟩) (O : Force.Preorder Γ ⟨C,D,q⟩)
    (check : Pf Γ (Force.checkAt t η) 120) (reply : AcceptPath Γ q t η C D B X) :
    Finish Γ ⟨C,D,q⟩ q t η B X := by
  intro m Δ f j v Y F S vv vq use
  let w : Site n := ⟨C,D,q⟩
  have r₁ := r.map j
  refine pad (allocate (d:=2^250+5) r₁ (.head _) (w.map f) (f t) (f η) v Y (f B) F S
    (E.map j) (carryPair j pair) (unions r₁) (pwr r₁) (vacant r₁) ?_) (by decide)
  intro k Ξ g l T a
  obtain ⟨hist,moves⟩ := use l T a
  have all := comp j l
  have vv₁ := Force.carryValid l vv
  have vq₁ := Force.carryEdge l vq
  have r₂ := r.map all
  have e := E.map all
  have ct := Decide.carryCheck all check
  refine reply (f:=g ∘ f) all (g v) T vv₁ vq₁ hist ?_
  exact Allocated.dense (w:=w.map (g ∘ f)) (X:=g (f X)) a (A.map all) (O.map all) e
    (carryPair all pair) (vacant r₂) (unique r₂ e) vv₁ (pad ct (by decide)) moves

def Listing (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Foundation.Data Γ ⟨C,B,q⟩ → Foundation.Data Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Finish Γ ⟨C',B',q⟩ q t η r' x' →
    Pf Γ .bot (2^250+2^248)

theorem Listing.paths (a : Listing Φ) : Paths (theory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid reply
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  have h : Ready Γ rules := (GroundRules.ready rules Φ).map i
  exact a j h c o p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid
    (finish h c.upper.eq c.upper.pairs H (high.pre q) z.check reply)

theorem ofListing (s : Shared Φ) (priceOK : ∀ p ∈ Φ, price p ≤ K)
    (lengthOK : Φ.length ≤ 2^235) (stable : Stable Φ) (a : Listing Φ) : DC.Exclusion := by
  refine ofPaths (Shared.append paid s) ?_ ?_
    (by have z : Stable theory := Stable.closedMap rules _; exact fun {_} f g e => Stable.append z stable f g e) a.paths
  · intro p h
    exact (List.mem_append.mp h).elim (cost p) (priceOK p)
  · rw [List.length_append,len]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
