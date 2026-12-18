import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexEqual
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewAvail
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique

/-! # The fixed section is the level at its rank -/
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

namespace DC
open GraphKit (singleFormula)
open Order.Compose (level)
open Order.Compose.Enclose (Upper)
open Q5Bounds.Theory (transitiveFormula)
open Line.Ground (inductionF)

def TransitiveAtFirst := D scope (ambient (transitiveFormula (0 : Fin 1))
  (fun _ => nm (arrive L))) (2^253+2^240)

private def inputs : List (HF.Formula 2) :=
  [rename (fun _ => 0) (transitiveFormula (0 : Fin 1)),
    closedAt rankFormula 0,
    closedAt levelFormula 0,
    closedAt singleFormula 0,
    Order.pairLaw 2,Order.closed 2 (Hierarchy.Compute.total .level),
    Order.closed 2 (univalent levelFormula),Order.closed 2 (PureZFCore.sentence .extensionality),
    Order.closed 2 (inductionF Order.Compose.Enclose.Q),Order.Compose.Rho.rank 0 1]

private def frameTheory := inputs ++ Stored.theory 2
private def sites := two (arrive L) kappa

private theorem closedSource {P : HF.Formula 2} (h : ClosedAtFirst P) :
    D scope (ambient (closedAt P (0 : Fin 2)) (nm ∘ sites)) (2^253+2^241) := by
  rw [← closedMap (fun _ : Fin 1 => (0 : Fin 2)) P 0,Local.ambientRename]
  exact h

private theorem proofInputs (a : TransitiveAtFirst) (levelUnique : TightAt levelFormula) (singleUnique : TightAt singleFormula) :
    Stored.S scope sites frameTheory (2^253+2^241) := by
  have hk := (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have hl := (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have v : ∀ i, H scope (sites i) (2^253+2^241) :=
    Fin.cases (Stored.grow hl) (Fin.cases (Stored.grow hk) fun i => i.elim0)
  have st := Stored.init eqLaws (d:=2^253+2^241) (by decide) sites v
  refine ⟨v,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    have zero : (nm ∘ sites) ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Local.ambientRename]; exact Stored.grow a
    · exact closedSource (firstClosure ranksRegistered rankTight (by decide +kernel))
    · exact closedSource (firstClosure levelsRegistered levelUnique (by decide +kernel))
    · exact closedSource (firstClosure singletonRegistered singleUnique (by decide +kernel))
    · rw [Order.pairLaw,Local.ambientRename,zero]
      exact Stored.grow (atRanks (Pairing.ground.enlarge (by decide) le_rfl))
    · rw [Order.closed,Local.ambientRename,zero]; exact Stored.grow (atRanks (Hierarchy.Compute.atSetup .level))
    · rw [Order.closed,Local.ambientRename,zero]; exact Stored.grow levelUnique
    · rw [Order.closed,Local.ambientRename,zero]
      exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
    · rw [Order.closed,Local.ambientRename,zero]
      have i := Hierarchy.inductionGround Order.Compose.Enclose.Q
        ((Order.Compose.Enclose.holdDepth _).trans (by decide))
      exact Stored.grow (atRanks (i.enlarge (by decide) le_rfl))
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      have r := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
      rw [Compose.weaken,value,binaryMap] at r
      exact Stored.grow r
  · exact st.facts _ h

private theorem identify : Pf frameTheory (level 1 0) 2000 := by
  have eq : Order.EqEnv frameTheory :=
    (Stored.env 2).weaken fun _ i => List.mem_append_right _ i
  have h : Upper frameTheory 0 := ⟨eq,
    get (.head _),
    get (.tail _ (.head _)),
    get (.tail _ (.tail _ (.head _))),
    get (.tail _ (.tail _ (.tail _ (.head _)))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩
  exact h.sectionLevel
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))

theorem firstLevelOf (a : TransitiveAtFirst) (levelUnique : TightAt levelFormula) (singleUnique : TightAt singleFormula) :
    D scope (levelLaw (arrive L) kappa) (2^253+2^242) := by
  have h := identify.transport le_rfl (proofInputs a levelUnique singleUnique)
  rw [Line.read_ambient,level,Local.ambientRename,SetArithmetic.two_map] at h
  exact Stored.grow h

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
