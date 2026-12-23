import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope

/-! # A single seven-name assignment for the stage and regularity deductions

Use the original guard and entry deductions before they were enlarged to
the rank computation's ceiling. This leaves room for a further transport.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (up)
open Stored (H D J)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private Stored.putMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain
namespace Index
open private keepJ keepFixed from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
namespace DC

def seven : Fin 7 → Idx frame :=
  Fin.cases (arrive E) (Fin.cases (arrive W) (Fin.cases (arrive R) (Fin.cases (arrive L)
    (SetArithmetic.three target kappa lambda))))

private theorem shortGuard {x : Idx env} (h : H Early.scope x 200) :
    H scope (arrive x) (2^253+2^243) :=
  Stored.grow (((((h.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))

private theorem shortY : H scope target 100000 :=
  Stored.grow ((((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))

theorem liveSeven : ∀ i, H scope (seven i) (2^253+2^243) := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  exact Fin.cases (Stored.grow prior.graph) (Fin.cases (shortGuard liveW) <|
    Fin.cases (Stored.grow prior.region) <| Fin.cases (shortGuard liveL) <|
    Fin.cases (Stored.grow shortY) <| Fin.cases (Stored.grow hk) <|
    Fin.cases (Stored.grow ht) fun i => i.elim0)

theorem shortWr : D scope (J (arrive E) (arrive W) (arrive R)) (2^253+2^243) :=
  Stored.grow (keepJ (keepJ (keepJ Early.arrow)))

theorem shortLy : D scope (Stored.J2 (arrive E) (arrive L) target) (2^253+2^243) :=
  Stored.grow (Stored.keepStep (Stored.keepStep Third.arrow))

theorem shortYr : D scope (mem target (arrive R)) (2^253+2^243) := by
  have a : D scope (lit target (arrive R)) 100002 :=
    Stored.grow ((((Third.literal.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))
  exact Stored.grow (Stored.putMember a (Stored.reflexive eqLaws (by decide) shortY))

theorem shortFixed : D scope (fixedLaw (arrive E) (arrive L)) (2^253+2^243) :=
  Stored.grow (keepFixed (keepFixed (keepFixed firstFixed)))

theorem shortK : D scope (value kappa (arrive L)) (2^253+2^243) := by
  have h := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
  rw [Compose.weaken,value,binaryMap] at h
  exact Stored.grow h

theorem shortT : D scope (value lambda target) (2^253+2^243) :=
  Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
