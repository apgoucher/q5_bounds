import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegion
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardTest

/-! # Both ordinal checks at the same pin

The anchor gives κ ∈ λ ∈ α(9), so transitivity puts κ below the
regular stage used by the upper listing. Apply the ordinal allocator
at that stage to κ. The check for λ is already the first entry of
the power chain. Cut the two rank and liveness proofs for each name
to local hypotheses, keeping their cost independent of the continuation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open private Collection.riseAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain

structure Head (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n) (B k : Fin n) : Prop where
  origin : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ
  un : Universe Γ α B W M
  high : Universe Γ (Upper.index α L) H W M
  chain : Upper.Chain Γ α L t
  ck : Pf Γ (checkAt k (α 6)) 0
  cl : Pf Γ (checkAt (t 0) (α 8)) 0
  left : Inside Γ (targetSite α) L k 0
  right : Inside Γ (targetSite α) L (t 0) 0

private theorem chainMap {r : Nat} {v : Fin (r+1) → Fin n}
    (a : Upper.Chain Γ α L v) (i : Force.extend f Γ Δ) :
    Upper.Chain Δ (f ∘ α) (f L) (f ∘ v) := by
  refine ⟨fun j => (a.inside j).map i,?_⟩
  intro j
  obtain ⟨Y,b,c⟩ := a.link j
  exact ⟨f Y,b.map i,c.map i⟩

theorem Head.map (a : Head ps Γ α W M L H t B k) (i : Force.extend f Γ Δ) :
    Head ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f B) (f k) :=
  ⟨comp a.origin i,a.un.map i,Upper.move a.high i,chainMap a.chain i,
    Decide.carryCheck i a.ck,Decide.carryCheck i a.cl,a.left.map i,a.right.map i⟩

theorem Head.fixed (a : Head ps Γ α W M L H t B k) : Checked.Transfer Γ α k (t 0) :=
  Checked.transfer a.origin Funded.rankPaid a.un (pad a.ck (by decide))

private theorem shorten {x : Fin n} (a : Inside Γ (targetSite α) L x (2^243))
    (go : ∀ {Δ}, Force.extend id Γ Δ → Inside Δ (targetSite α) L x 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+6) := by
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  have i : Force.extend id Γ (Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ p => .tail _ (.tail _ p)
  have b := go i ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  apply (a.low.cut ((Order.extra P a.live).cut b)).enlarge
  · simp only [price,Force.named,depth,Force.K]
    omega
  omega

theorem withHead (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α B W M)
    (high : Universe Γ (Upper.index α L) H W M)
    (check : Pf Γ (checkAt (t 0) (α 8)) 0)
    (chain : Upper.Chain Γ α L t)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k, Head ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f B) k → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^121) := by
  let P := HF.Formula.mem (α 6) (α 9)
  have i := Force.addContext Γ P
  have sm : Pf (P::Γ) P 0 := get List.mem_cons_self
  have r : Pf (P::Γ) .bot (max d T + 12+2500) := by
    refine pad (Upper.withOrdinal (d:=max d T+12) (x:=α 6) (comp e i) (Upper.move high i).data
      Funded.checkPaid Funded.checkLowPaid sm ?_) (by omega)
    intro m Δ f a k ck low
    have ia := comp i a
    refine pad (shorten (d:=max d T+6) low ?_) (by unfold T; omega)
    intro Θ b nk
    have u := comp ia b
    refine pad (shorten (d:=d) (α:=f ∘ α) ((chain.inside 0).map u) ?_)
      (by unfold T; omega)
    intro Ξ c nl
    have v := comp u c
    exact go v k ⟨comp e v,un.map v,Upper.move high v,chainMap chain v,
      Decide.carryCheck (comp b c) ck,Decide.carryCheck v check,nk.map c,nl⟩
  exact pad (r.inlineProof (Collection.riseAt e un)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
