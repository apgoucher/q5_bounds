import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionImages
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphMatch

/-! # Forced rank bounds at the condition of the regression test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Q5Bounds.Theory (transitiveFormula)
open Superhuge (both subset mapOn)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open private Nested.pw Nested.first Nested.step
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x u v z a l g r : Fin n}
open Measure.Pinned (targetSite)
open Force (Pf T get pad comp named tr Bundle)
open Atoms.EqLogic (memAt)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Checked.Card.above from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect
variable {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {W M L H q j D : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] tr memAt Force.checkAt

namespace Fifth

private def args (a D g : Fin n) (t : Fin 6 → Fin n) : Fin 9 → Fin n :=
  Fin.cases a (Fin.cases D (Fin.cases g t))

private theorem transitive (c : Frame ps Γ α W M L H t ρ j) (a g q : Fin n) :
    Pf Γ (tr (targetSite α) q (args a (ρ 4) g t) (transitiveFormula 3)) (52*T) := by
  let P := HF.Formula.mem (α 8) (α 9)
  have i := Force.addContext Γ P
  have o := Order.Compose.ordOfReg c.head.high.data.low.reg
  have l := Order.Compose.ordinalDown (Order.extra P o)
    (t:=α 8) (get (d:=0) List.mem_cons_self)
  have z := Checked.Card.transitiveAt (p:=q) (args a (ρ 4) g t) 3
    (comp c.head.origin i) (c.head.un.map i)
    (pad (Order.extra P c.head.right.live) (by decide))
    (pad (Order.extra P c.head.cl) (by decide)) (pad l (by decide))
  exact pad (z.inlineProof (Checked.Card.above c.head.origin c.head.un)) (by decide)

private theorem context (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T)) :
    Bundle.Ready Γ (targetSite α) q (args a (ρ 4) g t) basic (52*T) := by
  have rules : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  have v := pad vq (show 512 ≤ T by decide)
  have h := pad qp (show 512 ≤ T+5 by decide)
  let σ := args a (ρ 4) g t
  have power (i : Fin 5) :
      Pf Γ (tr (targetSite α) q σ
        (Nested.pw i.castSucc.succ.succ.succ i.succ.succ.succ.succ)) (52*T) := by
    rw [show Nested.pw i.castSucc.succ.succ.succ i.succ.succ.succ.succ =
      rename (three i.succ.succ.succ.succ i.castSucc.succ.succ.succ 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact pad (Force.down rules (by decide +kernel) c.ready.live v h (c.law i a))
      (by decide +kernel)
  refine ⟨⟨fun P hp => ?_⟩,v,Fin.cases (pad na (by decide)) (Fin.cases (c.ready.names 4)
    (Fin.cases (pad ng (by decide)) (fun k => pad (c.head.chain.inside k).live (by decide))))⟩
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show subset (0 : Fin 9) 1 = rename (two 0 1) (subset 0 1) from rfl,
      Force.trRename,SetArithmetic.two_map]
    exact pad sub (by decide)
  · rw [Force.trRename,SetArithmetic.two_map]
    exact pad (Force.down rules (by decide +kernel) c.ready.live v h c.domainCover)
      (by decide +kernel)
  · exact transitive c a g q
  · exact power 0
  · exact power 1
  · exact power 2
  · exact power 3
  · exact power 4

private theorem extra (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (3*T)) :
    Bundle Γ (targetSite α) q (args a (ρ 4) g t) more (52*T) := by
  have A := Listing.basis c.head.origin
  refine ⟨fun P i => ?_⟩
  simp only [more,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · rw [show mapOn (2 : Fin 9) 0 3 = rename (three 2 0 3) (mapOn 0 1 2) from rfl,
      Force.trRename,SetArithmetic.three_map]
    rw [← c.slot] at fn
    exact pad fn (by decide)
  · exact pad (closedAt (ForcedUnique.refl A (pad vq (by decide)))) (by decide)
  · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
  · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)

end Fifth

theorem Frame.subsetFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) q a (t 5)) (55*T) := by
  have b := Fifth.context c vq qp na na sub
  have r := b.force Fifth.boundSet le_rfl Fifth.sizes (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at r
  exact pad r (by decide)

theorem Frame.mapFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (sub : Pf Γ (tr (targetSite α) q (two a (ρ 4)) (subset 0 1)) (3*T))
    (fn : Pf Γ (tr (targetSite α) q (three g a (ρ 2)) (mapOn 0 1 2)) (3*T)) :
    Pf Γ (Atoms.EqLogic.memAt (targetSite α) q g (t 5)) (55*T) := by
  have b := Fifth.context c vq qp na ng sub
  have k : Bundle.Ready Γ (targetSite α) q (Fifth.args a (ρ 4) g t)
      (Fifth.basic ++ Fifth.more) (52*T) :=
    ⟨b.toBundle.append (Fifth.extra c vq fn),b.live,b.names⟩
  have r := k.force Fifth.boundMap le_rfl Fifth.allSizes (Listing.basis c.head.origin).order (by decide)
  rw [Listing.atomicAt] at r
  exact pad r (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
