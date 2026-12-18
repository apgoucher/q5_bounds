import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexHead
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

/-! Obtaining both forcing tables in the rank-witness scope. No order
witnesses are assumed. Their defining predicates and the actual level
at the first rank are used to produce the two tables. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace DC

private theorem fresh {p : Form (.raw :: F)} {q : HF.Formula 0}
    (i : D Γ (ambient q Fin.elim0) d) :
    D (p :: liftHyps .raw Γ) (ambient q Fin.elim0) (d+2) := by
  have t := i.lift .raw
  rw [shift,show (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 from funext fun i => i.elim0] at t
  exact t.weaken _

theorem atRanks {q : HF.Formula 0}
    (i : D context (ambient q Fin.elim0) d) :
    D scope (ambient q Fin.elim0) (d+14) :=
  fresh (fresh (fresh (fresh (fresh (fresh (fresh i))))))

def Law (P : HF.Formula 2) : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table P 0))))

def required (P : HF.Formula 2) : List (HF.Formula 2) :=
  [Order.closed 2 (Law P), level 0 1, rename (fun _ => 0) GraphKit.Orders.both]

private theorem orderSmall : depth GraphKit.Orders.both ≤ 571 := by
  have h := stageTight
  rw [dcStage,depth_and] at h
  omega

private theorem theOrdinal {P : HF.Formula 2} :
    Pf (required P) (ordinalFormula 0) 128 := by
  have t : Pf (required P) (rename (fun _ => 0) GraphKit.Orders.both) 0 :=
    get (.tail _ (.tail _ (.head _)))
  have h := (depth_rename (fun _ => (0 : Fin 2)) _).le.trans orderSmall
  rw [GraphKit.Orders.both,Line.rename_and] at t h
  have s := t.left (capGap (h.trans (by decide)))
  rw [depth_and] at h
  rw [GraphKit.stage,Line.rename_and] at s h
  have r := s.left (capGap (by omega))
  rw [Order.Compose.renOrd] at r
  exact Force.pad r (by decide)

theorem hasTable (P : HF.Formula 2) (small : depth (setF P) ≤ 430) :
    Pf (required P) (table P 0) 130 := by
  let g := (ordinalFormula (0 : Fin 2)).imp ((level 0 1).imp (table P 0))
  have q : depth g ≤ 2^252 := by
    have a := Order.Compose.ordDepth (0 : Fin 2)
    have b := Order.Compose.levelDepth (0 : Fin 2) 1
    simp only [g,table,depth,depth_rename,depth_ex]
    omega
  have f := Foundation.reopen (p:=g) q (by decide)
    (show Order.closed 2 (Law P) ∈ required P from .head _)
  have l : Pf (required P) (level 0 1) 0 := get (.tail _ (.head _))
  exact Force.ap (Force.ap f theOrdinal) l

abbrev OrderProof := D scope (atGraph kappa GraphKit.Orders.both) ceiling
abbrev LevelProof := D scope (levelLaw (arrive L) kappa) ceiling

theorem tableAt (o : OrderProof) (l : LevelProof) (P : HF.Formula 2)
    (small : depth (setF P) ≤ 430) (h : D scope (ambient (Law P) Fin.elim0) ceiling) :
    D scope (atGraph kappa (ex (setF P))) (ceiling+130) := by
  let σ := two kappa (arrive L)
  have i : Stored.S scope σ (required P) ceiling := by
    have v : ∀ j, H scope (σ j) ceiling := Fin.cases hK fun _ => hL
    refine ⟨v,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [required,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 from funext fun i => i.elim0]
      exact h
    · rw [level,Local.ambientRename,SetArithmetic.two_map]
      exact l
    · rw [Local.ambientRename]
      exact o
  have u := (hasTable P small).transport le_rfl i
  rw [Line.read_ambient,table,Local.ambientRename] at u
  exact u

theorem carrierAt (o : OrderProof) (l : LevelProof) :
    D scope (atGraph kappa (ex (setF carrierF))) (ceiling+130) :=
  tableAt o l _ (GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation ..).trans (by decide)))
    (Stored.grow (atRanks Hierarchy.FirstHead.carrierGround))
theorem edgeAt (o : OrderProof) (l : LevelProof) :
    D scope (atGraph kappa (ex (setF edgeF))) (ceiling+130) :=
  tableAt o l _ (GraphKit.Orders.dep_set _ (GraphKit.Orders.dep_edge.trans (by decide)))
    (Stored.grow (atRanks Hierarchy.FirstHead.edgeGround))

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
