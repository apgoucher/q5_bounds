import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosed

/-! # L is closed under each registered function -/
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

open private keepJ keepFixed keepGraph from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
open private rankInputs rankEnv from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique
open Order.Compose (sub)
namespace DC

def TightAt (P : HF.Formula 2) :=
  D scope (ambient (univalent P) Fin.elim0) (2^253+2^240)

theorem rankTight : TightAt rankFormula := by
  have h := Order.Compose.Rho.unique Order.Compose.Rho.inclusion rankEnv
    (.tail _ (.head _)) (.head _)
  have v := h.transport le_rfl rankInputs
  rw [Line.read_rename,Line.read_ambient,
      show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
        (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

private def points : Fin 5 → Idx frame :=
  Fin.cases (arrive E) (Fin.cases (arrive W) (SetArithmetic.three (arrive R) (arrive L) target))

private def inputs (P : HF.Formula 2) : List (HF.Formula 5) :=
  [rename Fin.elim0 (univalent P), registered 0 (.move P),
    registered 0 (.reflect P), covered 0 2,
    registered 0 (.move (.mem 0 1 : HF.Formula 2)), entry 0 1 2, VonNeumannArithmetic.twoStep 0 3 4,
    sub 1 4, fixedOn 0 3]

private def conditions (P : HF.Formula 2) := inputs P ++ Stored.theory 5

variable {P : HF.Formula 2}

private theorem activate {q : HF.Formula 1} (i : D opened (atGraph .here q) (2^253+100)) :
    D scope (atGraph (arrive E) q) (2^253+2^240) :=
  Stored.grow (keepGraph (keepGraph (keepGraph (keepGraph (keepGraph i)))))

private theorem sites (r : AvailableFunction P) (u : TightAt P) :
    Stored.S scope points (conditions P) (2^253+2^240) := by
  have hw := (((((liveW.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hl := (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hy := (((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y))
  have v : ∀ i, H scope (points i) (2^253+2^240) := Fin.cases (Stored.grow prior.graph)
    (Fin.cases (Stored.grow hw) <| Fin.cases (Stored.grow prior.region) <| Fin.cases
      (Stored.grow hl) <| Fin.cases (Stored.grow hy) fun i => i.elim0)
  have s := Stored.init eqLaws (d:=2^253+2^240) (by decide) points v
  refine ⟨v,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Local.ambientRename,
        show (nm ∘ points) ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0 from funext fun i => i.elim0]
      exact u
    · rw [registered,Local.ambientRename]; exact activate r.move
    · rw [registered,Local.ambientRename]; exact activate (Stored.grow r.pull)
    · rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
        Stored.readExists,Stored.readEntry]
      exact Stored.grow prior.inside
    · rw [registered,Local.ambientRename]; exact Stored.grow prior.tests.relate
    · rw [Stored.readEntry]; exact Stored.grow (keepJ (keepJ (keepJ Early.arrow)))
    · rw [Stored.readStep]; exact Stored.grow (Stored.keepStep (Stored.keepStep Third.arrow))
    · have i := belowImage
      rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
          from (SetArithmetic.two_map ..).symm] at i
      rw [sub,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readMember] at i ⊢
      exact Stored.grow i
    · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
      exact Stored.grow (keepFixed (keepFixed (keepFixed firstFixed)))
  · exact s.facts _ h

def ClosedAtFirst (P : HF.Formula 2) :=
  D scope (ambient (closedAt P (0 : Fin 1)) (fun _ => nm (arrive L))) (2^253+2^241)

theorem firstClosure (r : AvailableFunction P) (u : TightAt P) (sz : depth P ≤ 300) :
    ClosedAtFirst P := by
  have eq : Order.EqEnv (conditions P) :=
    (Stored.env 5).weaken fun _ i => List.mem_append_right _ i
  have a : FunctionAt (conditions P) 0 P := ⟨eq,sz.trans (by decide),
    get (.head _),get (.tail _ (.head _)),get (.tail _ (.tail _ (.head _)))⟩
  have s : Section (conditions P) 0 1 2 3 4 :=
    ⟨get (.tail _ (.tail _ (.tail _ (.head _)))),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))⟩
  have w := (s.closure a sz).transport le_rfl (sites r u)
  rw [Line.read_ambient,← closedMap (fun _ : Fin 1 => (3 : Fin 5)) P 0,Local.ambientRename] at w
  exact Stored.grow w

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
