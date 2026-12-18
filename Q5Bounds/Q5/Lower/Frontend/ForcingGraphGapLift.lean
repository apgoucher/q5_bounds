import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGap

/-! # Retaining the five graph laws under fresh level names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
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
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open Compose (rImp)
variable {G : Ctx} {P : HF.Formula 1}

theorem renameAtGraph (f : VariableRenaming F G) (E : Idx F) (P : HF.Formula 1) :
    (atGraph E P).renameFree f = atGraph (f E) P := by
  refine Eq.trans (Formula.substituteMapped_of_renaming f (atGraph E P)).symm ?_
  change inst (ambient P (fun _ => nm E)) (VariableSubstitution.of_renaming f) = _
  rw [Local.substAmbient]
  rfl

theorem liftAtGraph (v : D Γ (atGraph E P) d) :
    D (liftHyps .raw Γ) (atGraph (up E) P) (d+1) := by
  have k := v.lift .raw
  rw [Compose.weaken,renameAtGraph] at k
  exact k

theorem Laws.lift (r : Laws Γ E d) :
    Laws (liftHyps .raw Γ) (up E) (d+1) :=
  ⟨liftAtGraph r.lower,liftAtGraph r.send,liftAtGraph r.pass,
    liftAtGraph r.reflect,liftAtGraph r.relate⟩

theorem Laws.weaken (r : Laws Γ E d) (P : Form F) :
    Laws (P :: Γ) E (d+1) :=
  ⟨r.lower.weaken P,r.send.weaken P,r.pass.weaken P,r.reflect.weaken P,r.relate.weaken P⟩

theorem Laws.pad (r : Laws Γ E d) (h : d ≤ k) : Laws Γ E k :=
  ⟨r.lower.enlarge le_rfl h,r.send.enlarge le_rfl h,r.pass.enlarge le_rfl h,
    r.reflect.enlarge le_rfl h,r.relate.enlarge le_rfl h⟩

theorem rTotal (f : VariableRenaming F G) (E R : Idx F) :
    (totalLaw E R).renameFree f = totalLaw (f E) (f R) := by
  rw [totalLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rImage,RawCollect.rMem]
  rfl

theorem rCovered (f : VariableRenaming F G) (E R : Idx F) :
    (coveredLaw E R).renameFree f = coveredLaw (f E) (f R) := by
  rw [coveredLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rImage,RawCollect.rMem]
  rfl

theorem rFixed (f : VariableRenaming F G) (E L : Idx F) :
    (fixedLaw E L).renameFree f = fixedLaw (f E) (f L) := by
  rw [fixedLaw,Stored.guardedForall,rename_forall,rImp,rImp,Stored.rJ,RawCollect.rMem]
  rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
