import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueCardinal

/-! # Lifting initiality on the checked edge

The ordinary deduction projecting initiality has nearly the full cost
of the assertion for κ. Cutting it into the transfer argument keeps the
two proof heights independent.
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

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)
open Checked.Card (initial numbersBelow)
namespace Larger
open Measure (Pr take specialize move)
open Collection.Cross (upMem downMem upEx downNot downImp downAnd)

open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

private theorem start (c : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)) (319*T+1440) := by
  have h := c.card
  rw [show uncountableCardinal (1 : Fin 7) =
    rename (three 1 1 1) (uncountableCardinal 0) from rfl,Force.trRename,SetArithmetic.three_map] at h
  have ns := c.ready.names 1
  have r : Bundle.Ready Γ (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1))
      [uncountableCardinal 0] (319*T) := by
    refine ⟨⟨fun P i => ?_⟩,c.ready.live,Fin.cases ns (Fin.cases ns (Fin.cases ns fun i => i.elim0))⟩
    obtain rfl := List.mem_singleton.mp i
    exact h
  exact r.force project le_rfl (by
    intro P i
    obtain rfl := List.mem_singleton.mp i
    decide +kernel) (Listing.basis c.head.origin).order (by decide)

private theorem oneSend (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp)
    (k : Pf Γ (.mem x S) T) (arrow : Pf Γ (entry (α 5) x y) (21*T))
    (h : Pf Γ (tr (targetSite α) (α 13) (three x x x) (claim 0)) 0) :
    Pf Γ (tr (targetSite α) (α 13) (three y y y) (claim 0)) (291*T) := by
  have e := c.frame.head.origin
  have A := Listing.basis e
  let P := entry (α 5) x y
  have i := Force.addContext Γ P
  have l : Pf (P::Γ) P T := get List.mem_cons_self
  have live := Collection.Cross.atThree (Q:=fun z => Pf (P::Γ) (.mem z S) T)
    (x:=x) (y:=x) (z:=x) (Order.extra P k) (Order.extra P k) (Order.extra P k)
  have links := Collection.Cross.atLinks (x:=x) (y:=x) (z:=x)
    (x':=y) (y':=y) (z':=y) l l l
  have pin := Force.self A.order c.frame.ready.live
  have sent := Run.send a.run (σ:=three x x x) (τ:=three y y y)
    (P:=claim 0) a.rooms a.paid (comp e i) (c.dom.map i)
    (Order.extra P c.frame.ready.live) (pad (Order.extra P pin) (by decide))
    live links (by decide +kernel) (downward bij) (by decide) (pad (Order.extra P h) (by decide))
  exact pad (sent.inlineProof arrow) (by decide)

private theorem send (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp)
    (h : Pf Γ (tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)) 0) :
    Pf Γ (tr (targetSite α) (α 13) (three (ρ 2) (ρ 2) (ρ 2)) (claim 0)) (300*T) := by
  obtain ⟨m,_,_,ms,l,r⟩ := c.checkPair a
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have h₁ := oneSend c a bij k l h
  let B := tr (targetSite α) (α 13) (three m m m) (claim 0)
  have i := Force.addContext Γ B
  have h₂ := oneSend (x:=m) (y:=ρ 2) (c.map i) a bij (Order.extra B ms)
    (Order.extra B r) (get List.mem_cons_self)
  have d := lowTr (a:=claim (0 : Fin 3)) (targetSite α) (α 13) (three m m m) (by decide +kernel)
  have d' := lowTr (a:=claim (0 : Fin 3)) (targetSite (id ∘ α)) ((id ∘ α) 13)
    (three (ρ 2) (ρ 2) (ρ 2)) (by decide +kernel)
  apply (h₁.cut h₂).enlarge _ (by decide)
  simp only [price,Force.K,depth];omega

theorem lift (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (bij : BijUp) :
    Pf Γ (tr (targetSite α) (α 13) ρ (claim 2)) (319*T+1500) := by
  let P := tr (targetSite α) (α 13) (three (ρ 1) (ρ 1) (ρ 1)) (claim 0)
  have i := Force.addContext Γ P
  have h := send (c.map i) a bij (get List.mem_cons_self)
  rw [show claim (2 : Fin 7) = rename (three 2 2 2) (claim 0) from rfl,
    Force.trRename,SetArithmetic.three_map]
  have d := lowTr (a:=claim (0 : Fin 3)) (targetSite α) (α 13)
    (three (ρ 1) (ρ 1) (ρ 1)) (by decide +kernel)
  have d' := lowTr (a:=claim (0 : Fin 3)) (targetSite (id ∘ α)) ((id ∘ α) 13)
    (three ((id ∘ ρ) 2) ((id ∘ ρ) 2) ((id ∘ ρ) 2)) (by decide +kernel)
  apply ((start c.frame).cut h).enlarge _ (by decide)
  simp only [price,Force.K,depth]
  omega

theorem card (a : Transport ps) (bij : BijUp) :
    Required ps (uncountableCardinal 2) := by
  intro n Γ α W M L H t ρ j S u c
  have b : Bundle.Ready Γ (targetSite α) (α 13) ρ facts (319*T+1500) := by
    refine ⟨⟨fun P i => ?_⟩,c.frame.ready.live,c.frame.ready.names⟩
    simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl
    · exact pad c.frame.card (by decide)
    · exact pad c.frame.edge (by decide)
    · exact lift c a bij
  have v := b.force combine le_rfl (by
    simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide +kernel) (Listing.basis c.frame.head.origin).order (by decide)
  exact pad v (by decide)

end Larger

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
