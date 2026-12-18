import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead

/-! # The context of the thirteen tests

The initial assignment has placeholders for the measure and domain.
After selecting them the ordinal, cardinal and graph arguments still
use the two original checks. Transport the entire context whenever
opening a test at a fresh condition or argument.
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

open Measure (down cut low first next)
open Measure.Seed (defines hit reflects enumerates regression transferRegression fiber slice)
open Measure.Seed.Support (test)
open Measure.Seed.Support.Pick (Selections assign afterHeight ordinals ordinalCuts)
open Superhuge (domain uncountableCardinal subset bijective)
open Q5Bounds.Theory (transitiveFormula)

/-- Until the two selections, use the old listing in the vacant slots. -/
def slots (B k l J s : Fin n) : Fin 7 → Fin n :=
  Fin.cases B (Fin.cases k (Fin.cases l (Fin.cases B (Fin.cases B (two J s)))))

theorem Head.names (a : Head ps Γ α W M L H t B k)
    (nj : Pf Γ (named (targetSite α) J) 512) (ns : Pf Γ (named (targetSite α) s) 512) :
    ∀ i, Pf Γ (named (targetSite α) (slots B k (t 0) J s i)) 512 := by
  have b := pad a.un.name (show 0 ≤ 512 by decide)
  exact Fin.cases b (Fin.cases (pad a.left.live (by decide))
    (Fin.cases (pad a.right.live (by decide)) (Fin.cases b (Fin.cases b
    (Fin.cases nj (Fin.cases ns (fun i => i.elim0)))))))

structure Frame (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n)
    (ρ : Fin 7 → Fin n) (j : Fin n) : Prop where
  head : Head ps Γ α W M L H t (ρ 0) (ρ 1)
  slot : t 0 = ρ 2
  trace : Pf Γ (named (targetSite α) (ρ 5)) 512
  seed : Pf Γ (named (targetSite α) (ρ 6)) 512
  restriction : Pf Γ (named (targetSite α) j) 512
  sel : Selections Γ (targetSite α) ρ (t 1) (t 2)
  ready : Bundle.Ready Γ (targetSite α) (α 13) ρ
    [domain 4 1 2,defines 3 4 5 6] (320*T+11840)
  card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T)
  lower : Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (320*T)
  height : Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T)

namespace Frame
variable (a : Frame ps Γ α W M L H t ρ j)
include a

theorem map (i : Force.extend f Γ Δ) :
    Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f ∘ ρ) (f j) :=
  ⟨a.head.map i,congrArg f a.slot,carry i a.trace,carry i a.seed,carry i a.restriction,
    a.sel.map i,a.ready.map i,Force.carryTr i a.card,Force.carryTr i a.lower,
    Force.carryTr i a.height⟩

theorem checks :
    Pf Γ (checkAt (ρ 1) (α 6)) 0 ∧ Pf Γ (checkAt (ρ 2) (α 8)) 0 :=
  ⟨a.head.ck,a.slot ▸ a.head.cl⟩

theorem edge : Pf Γ (tr (targetSite α) (α 13) ρ (.mem 1 2)) (T+1325) := by
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  exact Measure.Seed.Support.cardEdgeAtHead ρ a.head.origin col a.ready.live a.checks.1 a.checks.2

theorem cuts :
    Pf Γ (tr (targetSite α) (α 13) ρ (cut 0 1)) (320*T+11840) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (low 0 1)) (320*T+11840) := by
  obtain ⟨l,r⟩ := ordinalCuts (Listing.basis a.head.origin).order a.ready.live a.ready.names
    a.lower a.height (pad a.card (by decide)) (by decide)
  exact ⟨pad l (by decide),pad r (by decide)⟩

theorem powers :
    Pf Γ (tr (targetSite α) (α 13) (two (t 1) (ρ 2)) Measure.Seed.Support.Pick.covers)
      (51*T+1280) ∧
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (ρ 2)) Measure.Seed.Support.Pick.families)
      (51*T+1280) := by
  rw [← a.slot]
  exact a.head.chain.covering a.head.origin

theorem member (i : Fin 6) :
    Pf Γ (tr (targetSite α) (α 13) (two H (t i)) (.mem 1 0)) (320*T) :=
  a.head.chain.memberAt a.head.origin a.head.high i

theorem law (i : Fin 5) (b : Fin n) :
    Pf Γ (tr (targetSite α) (α 13) (three (t i.succ) (t i.castSucc) b) Power.claim) (51*T) :=
  a.head.chain.powerAt a.head.origin i b

end Frame

/-! The enumerating bijection also witnesses the order type when it preserves
and reflects membership. Its coverage provides half the regression test. -/
open Measure (Pr take)
open Superhuge (both orderType)
variable {p : Fin n} {w : Force.Site n}

def preserves (j : Fin n) : HF.Formula n :=
  .all (.all (.all (.all (.imp (entry j.succ.succ.succ.succ 3 1)
    (.imp (entry j.succ.succ.succ.succ 2 0) (both (.mem 3 2) (.mem 1 0)))))))

private def tests : List (HF.Formula 3) := [bijective 0 1 2,preserves 0]

private theorem iso : Pr tests (rename (two 2 1) (orderType 0 1)) 36 := by
  have bij : Pr tests (bijective 0 1 2) 0 := take List.mem_cons_self
  have ord : Pr tests (preserves 0) 0 := take (.tail _ List.mem_cons_self)
  exact Deriv.exI 0 (bij.andI ord (by decide +kernel)) (by decide +kernel)

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem orderTypeAt (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (named w (ρ i)) T)
    (live : Pf Γ (named w j) T)
    (bij : Pf Γ (tr w p (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) (320*T))
    (ord : Pf Γ (tr w p (fun _ => j) (preserves (0 : Fin 1))) (320*T)) :
    Pf Γ (tr w p (two (ρ 6) (ρ 2)) (orderType 0 1)) (320*T+720) := by
  let σ := three j (ρ 2) (ρ 6)
  have r : Bundle.Ready Γ w p σ tests (320*T) := by
    refine ⟨⟨fun q h => ?_⟩,vp,Fin.cases live (Fin.cases (names 2) (fun _ => names 6))⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact bij
    obtain rfl := List.mem_singleton.mp h
    rw [show preserves (0 : Fin 3) = rename (fun _ => 0) (preserves (0 : Fin 1)) from rfl,
      Force.trRename]
    exact ord
  have ans := r.force iso le_rfl small laws (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at ans
  exact ans

theorem graphRegression (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (named w (ρ i)) T)
    (cover : Pf Γ (tr w p ρ (Measure.Seed.covers 5 6 2)) (320*T+3980))
    (reg : Pf Γ (tr w p ρ (transferRegression 4 5 6 2)) (320*T+11360)) :
    Pf Γ (tr w p ρ (regression 4 5 6 2)) (320*T+11840) := by
  let inputs : List (HF.Formula 7) := [Measure.Seed.covers 5 6 2,transferRegression 4 5 6 2]
  have l : Pr inputs (Measure.Seed.covers 5 6 2) 0 := take List.mem_cons_self
  have r : Pr inputs (transferRegression 4 5 6 2) 0 := take (.tail _ List.mem_cons_self)
  have bound := Measure.Seed.regressionDepth (4 : Fin 7) 5 6 2
  have step := l.andI r (Measure.cost (bound.trans (by decide)))
  have ready : Bundle.Ready Γ w p ρ inputs (320*T+11360) := by
    refine ⟨⟨fun q h => ?_⟩,vp,names⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact pad cover (by decide)
    obtain rfl := List.mem_singleton.mp h
    exact reg
  have size : ∀ q ∈ inputs, depth q ≤ 2^220 := by
    rw [regression,GraphKit.depth_and] at bound
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    obtain rfl := List.mem_singleton.mp h
    omega
  exact ready.force step le_rfl size laws (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
