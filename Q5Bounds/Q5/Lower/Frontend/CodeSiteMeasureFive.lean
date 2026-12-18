import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperCheck
import Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerLaw

/-! # Iterating the upper allocation in one name assignment

Every link retains both the actual filter and the universal power law.
The input name and the adjacent output are transported to the same
context as the next link. The induction is external and costs one
allocation per link.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done bounded trans ordOfReg)
open Force (Pf T named get pad carry comp carryValid carryEdge)
open Decide
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
namespace Upper

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z : Fin n}

structure Chain (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (L : Fin n)
    (t : Fin (k+1) → Fin n) : Prop where
  inside : ∀ i, Inside Γ (targetSite α) L (t i) (2^243)
  link : ∀ i : Fin k, ∃ J, Power.Filtered Γ (targetSite α) (t i.castSucc) J (t i.succ) ∧
    Power.Rows Γ (targetSite α) (t i.castSucc) (t i.succ)

theorem Chain.prepend {t : Fin (k+1) → Fin m} {J : Fin n} (i : Force.extend f Γ Δ)
    (low : Inside Γ (targetSite α) L u (2^243))
    (tab : Power.Filtered Γ (targetSite α) u J z) (rows : Power.Rows Γ (targetSite α) u z)
    (start : t 0 = f z) (tail : Chain Δ (f ∘ α) (f L) t) :
    Chain Δ (f ∘ α) (f L) (Fin.cases (f u) t) := by
  constructor
  · intro j
    induction j using Fin.cases with
    | zero => exact low.map i
    | succ j => exact tail.inside j
  · intro j
    induction j using Fin.cases with
    | zero =>
      change ∃ b, Power.Filtered Δ _ (f u) b (t 0) ∧ Power.Rows Δ _ (f u) (t 0)
      rw [start]
      exact ⟨f J,tab.map i,rows.map i⟩
    | succ j => exact tail.link j

theorem withChain (k : Nat) (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (sheet : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (run : AtHead Ω) (low : Inside Γ (targetSite α) L u (2^243))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t : Fin (k+1) → Fin m, t 0 = f u →
      Chain Δ (f ∘ α) (f L) t → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243) + k * 2^121) := by
  induction k generalizing n with
  | zero =>
    have same : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
    exact pad (go same (fun _ => u) rfl ⟨fun _ => low,fun i => i.elim0⟩) (by omega)
  | succ k ih =>
    refine pad (allocate (d:=max d (2^243) + k * 2^121) e un paid sheet run low ?_)
      (by rw [Nat.succ_mul]; omega)
    intro m Δ f i J z nz tab rows
    refine ih (comp e i) (move un i) nz ?_
    intro l Ξ g j t start tail
    let names : Fin (k+2) → Fin l := Fin.cases (g (f u)) t
    have c : Chain Ξ ((g ∘ f) ∘ α) (g (f L)) names :=
      Chain.prepend (α:=f ∘ α) j (low.map i) tab rows start tail
    exact go (comp i j) names rfl c

/-- The actual funded site gives all six names, from the check of λ to
the fifth power. The head decision premise is independent of the chain. -/
theorem five {ps : List (HF.Formula 5)}
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α U W M) (run : AtHead (Funded.inputs ps))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L H, Universe Δ (index (f ∘ α) L) H (f W) (f M) →
      ∀ t : Fin 6 → Fin m, Pf Δ (Force.checkAt (t 0) (f (α 8))) 0 →
      Chain Δ (f ∘ α) L t → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^145) := by
  refine pad (withLambda (d:=max d (2^243)+5*2^121) e un Funded.checkPaid
    Funded.checkLowPaid ?_) (by unfold T; omega)
  intro m Δ f i L H y high ck low
  refine withChain 5 (comp e i) high Funded.powerPaid Funded.recodePaid run low ?_
  intro l Ξ g j t start c
  refine go (comp i j) (g L) (g H) (move high j) t ?_ c
  rw [start]
  exact carryCheck j ck

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Atoms.EqLogic (eqAt)

/-- Eliminate the table for any adjacent entries, with the original
pin and arbitrary ambient competitors. The unused third slot can be
the name of the rank itself. -/
theorem Chain.powerAt {t : Fin (k+1) → Fin n} (c : Chain Γ α L t)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (i : Fin k) (B : Fin n) :
    Pf Γ (Force.tr (targetSite α) (α 13)
      (Fin.cases (t i.succ) (two (t i.castSucc) B)) Power.claim) (51*T) := by
  obtain ⟨_,_,rows⟩ := c.link i
  let V := Force.valid (targetSite α) (α 13)
  let E := eqAt (targetSite α) (α 13) (t i.castSucc) (t i.castSucc)
  have v : Pf Γ V T := Measure.Pinned.validAt e
  have a : Pf Γ E (T+1) := Force.ap ((basis e).here.refl _ _) v
  have j : Force.extend id Γ (E :: V :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have u : Pf (E::V::Γ) V 512 := get (.tail _ List.mem_cons_self)
  have q : Pf (E::V::Γ) E 512 := get List.mem_cons_self
  have out := Power.law (x:=t i.castSucc) (u:=t i.castSucc) (z:=t i.succ)
    ((basis e).map j) ((Union.preorderAt e).map j) (rows.map j) u q B
  exact pad ((out.inlineProof (Order.extra V a)).inlineProof v) (by decide)

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
