import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
import Q5Bounds.Q5.Lower.Frontend.CodeCheckEmpty
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

/-! # The empty check at the common pin

An empty set serves as its own check. It lies in the lower level and
is a live name because zero is a ground number. The ground graph thus
fixes this particular name before any property of the trace is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {U W M z : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

private theorem checked (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Pf Γ (empty z) 0) :
    Pf Γ (named (targetSite α) z) (3*T) ∧
    Pf Γ (tr (targetSite α) (α 13) (fun _ => z) (empty (0 : Fin 1))) (5*T) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have i := comp (Select.headExtension (setupTheory Λ)) e
  have k := (setupLaws Λ).map i
  have r := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have c := Decide.CheckEmpty.check k.nums.eq k.pair a
  let P := Force.checkAt z z
  have j := Force.addContext Γ P
  have h : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have n₀ := (k.map j).nums.isZeroNumber (pad (Order.extra P a) (by decide))
  have live := r.live (comp i j) z z n₀ h
  have vac : Decide.EmptyAt (P :: Γ) (targetSite α) z :=
    Decide.emptyCheck (Decide.children (k.map j).nums.eq (targetSite α)) h
      (pad (Order.extra P a) (by decide))
  constructor
  · apply (c.cut live).enlarge _ (by decide)
    have s := Decide.checkDepth z z
    simp only [price,depth,named,K]
    omega
  · change Pf Γ (tr (targetSite α) (α 13) (fun _ => z)
      (rename (fun _ : Fin 3 => (0 : Fin 1)) (empty 0))) _
    rw [Force.trRename]
    exact pad ((Decide.forceEmpty (fun _ => z) ((Listing.basis e).map j)
      (α 13) vac).inlineProof c) (by decide)

/-- The witness, its ground graph edge and its forced emptiness all
concern the same variable. Both local assumptions disappear on return. -/
theorem withZero {q : HF.Formula n} (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (room : price q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (57+2^120) →
      Pf Δ (entry (f (α 5)) z z) T →
      Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => z) (empty (0 : Fin 1))) (5*T) →
      Pf Δ (rename f q) d) :
    Pf Γ q (max d (3*T) + 51) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have existsZero := Decide.NumberCases.obtainZero k.nums.seed
  let P := empty (0 : Fin (n+1))
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have a : Pf Δ P 0 := get List.mem_cons_self
  obtain ⟨live,vac⟩ := checked (z:=0) (comp e i) a
  let Q := named (targetSite (Fin.succ ∘ α)) 0
  have j := Force.addContext Δ Q
  have l := comp i j
  have low : Inside (Q :: Δ) (targetSite (Fin.succ ∘ α)) (α 12).succ 0 (57+2^120) :=
    ⟨pad ((u.map l).data.low.emptyMember (y:=0) (get (.tail _ List.mem_cons_self))) (by decide),
      get List.mem_cons_self⟩
  have edge := Collection.fixed (comp e l) low
  have result := go l 0 low edge (Order.extra Q vac)
  have out : Pf Δ (rename Fin.succ q) (max d (3*T) + 3) := by
    apply (live.cut result).enlarge _ (by omega)
    simp only [price,depth,GraphKit.depth_rename,named,K] at room ⊢
    omega
  exact pad (existsZero.exE out (of_decide_eq_true rfl) room) (by unfold T; omega)

/-- Only the empty input is needed. The actual ground graph edge is
available when applying the restriction defining the named trace. -/
def ZeroRows (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (57+2^120) →
    Pf Δ (entry (f (α 5)) z z) T →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => z) (empty (0 : Fin 1))) (5*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (three (f J) z z) (entry 0 1 2)) (320*T)

open Measure (Pr specialize take)
open Superhuge (both subset)

private def lastLink : List (HF.Formula 3) := [Power.claim,empty 2]

private theorem belongs : Pr lastLink (.mem 2 0) 48 := by
  have z₀ : Pr lastLink (empty 2) 0 := take (.tail _ List.mem_cons_self)
  have no : Pr (lastLink.map (rename Fin.succ)) (.imp (.mem 0 3) .bot) 2 :=
    z₀.fresh.enlarge (by decide) le_rfl
  have bad := Measure.ap (Order.AtRank.extra (.mem 0 3) no) (take (d:=0) List.mem_cons_self)
  have vac : Pr lastLink (subset 2 1) 24 :=
    (Order.AtRank.extra (.imp (.mem 0 2) .bot) bad).impI.classical.impI.allI.enlarge
      (by decide) (by decide)
  have power : Pr lastLink Power.claim 0 := take List.mem_cons_self
  have atZero : Pr lastLink (both (.mem 2 0) (subset 2 1)) 2 :=
    specialize power 2 (by decide)
  exact Measure.pad (Measure.ap (atZero.right (by decide)) vac) (by decide)

/-- The empty check is a subset of the fourth power. Thus the final
power law places it within the domain of a trace restricted to the fifth. -/
theorem inFifth {L : Fin n} {t : Fin 6 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ) (chain : Upper.Chain Γ α L t)
    (live : Pf Γ (named (targetSite α) z) T)
    (zero : Pf Γ (tr (targetSite α) (α 13) (fun _ => z) (empty (0 : Fin 1))) (5*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) (α 13) z (t 5)) (52*T) := by
  let σ := three (t 5) (t 4) z
  have env : Force.Bundle.Ready Γ (targetSite α) (α 13) σ lastLink (51*T) := by
    refine ⟨⟨fun q h => ?_⟩,validAt e,?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact chain.powerAt e 4 z
      obtain rfl := List.mem_singleton.mp h
      rw [show empty (2 : Fin 3) = rename (fun _ => 2) (empty (0 : Fin 1)) from rfl,
        Force.trRename]
      exact pad zero (by decide)
    · exact Fin.cases (pad (chain.inside 5).live (by decide))
        (Fin.cases (pad (chain.inside 4).live (by decide)) (fun _ => live))
  have sm : ∀ q ∈ lastLink, depth q ≤ 2^220 := by
    simp only [lastLink,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide
  have a := env.force belongs le_rfl sm (Listing.basis e).order (by decide)
  rw [Listing.atomicAt] at a
  exact pad a (by decide)

/-- The reflection test for the actual name assignment at the pin. -/
theorem reflectsAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) T)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (rows : ZeroRows Γ α (ρ 5)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Measure.Seed.reflects 4 5 6)) (320*T+11840) := by
  have sz := lowTr (a:=Measure.Seed.reflects 4 5 6) (targetSite α) (α 13) ρ (by decide)
  refine pad (withZero (d:=320*T+11400) e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i z low fixed zero
  have D := Listing.basis (comp e i)
  have v := validAt (comp e i)
  have same : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f (ρ 5)) z)
      (entry 0 1 1)) (320*T) := by
    rw [show entry (0 : Fin 2) 1 1 = rename (three 0 1 1) (entry 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact rows i z low fixed zero
  have r := reflectsZero (ρ:=f ∘ ρ) (z:=z) (h:=320*T) D.order
    (ForcedUnique.equalities D (u.map i).closure v (by decide)) v
    (fun j => carry i (names j)) (pad low.live (by decide))
    (pad zero (by decide)) (Force.carryTr i fn) same (by decide)
  rw [tr,Line.Ground.renameTranslate]
  unfold tr at r
  exact r

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
