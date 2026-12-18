import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionExpose

/-! # Descending graph entries at the cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

private def pairRows (i j l : Fin r) :=
  andF (doubleton i.succ.succ i.succ.succ 1)
    (andF (doubleton i.succ.succ j.succ.succ 0) (doubleton 1 0 l.succ.succ))

private theorem eitherGuard (i j l : Fin r) (a : Fin (r+2)) (e : a = 1 ∨ a = 0) :
    ShowsMember (pairRows i j l) a l.succ.succ (3*T+8) := by
  unfold pairRows
  intro n Γ w p σ s vp nx yes
  exact ShowsMember.right (A:=doubleton i.succ.succ i.succ.succ 1)
    (ShowsMember.right (A:=doubleton i.succ.succ j.succ.succ 0)
      (pairShows 1 0 l.succ.succ a e)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (σ:=σ) s vp nx yes

private theorem outerGuard (i j l : Fin r) : Guard (ex (pairRows i j l)) :=
  guardShows (j:=l) (ShowsMember.existsAt (G:=pairRows i j l) (i:=0) (j:=l.succ)
    (eitherGuard i j l 1 (.inl rfl)) (of_decide_eq_true rfl)) (by decide)

private theorem innerGuard (i j l : Fin r) : Guard (pairRows i j l) :=
  guardShows (j:=l.succ) (eitherGuard i j l 0 (.inr rfl)) (by decide)

theorem downOrdered (i j l : Fin r) : Down (VonNeumannArithmetic.ordered i j l) (33*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx (outerGuard i j l)
    (downEx (innerGuard i j l)
      (downAnd (downPair i.succ.succ i.succ.succ 1)
        (downAnd (downPair i.succ.succ j.succ.succ 0) (downPair 1 0 l.succ.succ)
          (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downEntry (l i j : Fin r) : Down (entry l i j) (34*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (VonNeumannArithmetic.ordered i.succ j.succ 0) (.mem 0 l.succ)) :=
    guardShows (j:=l) (ShowsMember.right (A:=VonNeumannArithmetic.ordered i.succ j.succ 0)
      (memberShows 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (downEx guard (downAnd (downOrdered i.succ j.succ 0) (downMem 0 l.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

def SignedAction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {D},
      Pf Γ (Order.describes edgeF D (α 9)) 0 →
      ∀ (σ τ : Fin 3 → Fin n) (u : HF.Formula 3), (u = row ∨ u = Force.N bound) →
      (∀ i, Pf Γ (.mem (σ i) S) T) → (∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) →
      Pf (Measure.Pinned.linked Γ (sourceSite α D S) (α 5))
        (Measure.Pinned.atImages (sourceSite α D S) (targetSite α) (α 5) σ τ u) (220*T)

def ListedAction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {W M A S}, Domain Γ α W M A S → ∀ {U}, Universe Γ α U W M →
    ∀ {L V}, Universe Γ (middle α L) V W M → Pf Γ (entry (α 5) U V) (60*T)

theorem graphComparison (h : Payment Ω) (images : SignedAction Ω) (listed : ListedAction Ω) :
    Comparison Ω := by
  refine ⟨images,listed,?_,?_⟩
  · intro n Γ α e W M A S a D p c d q σ ns yes
    have s : State Γ α D S := ⟨⟨Ω,W,M,A,h,e,a⟩,d,⟨σ 0,ns 0⟩⟩
    exact pad (Down.take (downEntry (r:=3) 2 0 1) (by decide) s q ns yes) (by decide)
  · intro n Γ α e W M A S a D p c d q σ ns yes
    have s : State Γ α D S := ⟨⟨Ω,W,M,A,h,e,a⟩,d,⟨σ 0,ns 0⟩⟩
    exact pad (Up.take upBound (by decide) s q ns yes) (by decide)

end Cross

theorem ofGraph {ps : List (HF.Formula 5)} (run : Upper.AtHead (Funded.inputs ps))
    (images : Cross.SignedAction (Funded.inputs ps)) (listed : Cross.ListedAction (Funded.inputs ps)) :
    Test (Funded.inputs ps) Prepared.Tag.collectionF :=
  ofComparison run Funded.collectionPaid (Cross.graphComparison Funded.collectionPaid images listed)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
