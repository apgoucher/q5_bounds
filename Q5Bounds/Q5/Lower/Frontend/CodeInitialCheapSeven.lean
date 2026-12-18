import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection

/-! # The seven live names need no graph movement

The graph and its domain were hereditary at the original declaration.
Lift those two proofs directly, without paying for all the section laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (up)
open Stored (H)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private Assemble.graphLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw
open private Gap.regionLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphLevels
open private shortY from Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection

private theorem retain {x : Idx before} (h : H opened x 100) :
    H Early.scope (up (up x)) 200 :=
  Stored.grow ((((h.lift .raw).weaken first).lift .raw).weaken second)

private theorem atRanksGuard {x : Idx env} (h : H Early.scope x 200) :
    H scope (arrive x) 1000000 :=
  Stored.grow (((((h.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))

theorem cheapSeven : ∀ i, H scope (seven i) 1000000 := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  exact Fin.cases (atRanksGuard (retain Assemble.graphLive)) (Fin.cases (atRanksGuard liveW) <|
    Fin.cases (atRanksGuard (retain Gap.regionLive)) <| Fin.cases (atRanksGuard liveL) <|
    Fin.cases (Stored.grow shortY) <| Fin.cases (Stored.grow hk) <|
    Fin.cases (Stored.grow ht) fun i => i.elim0)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
