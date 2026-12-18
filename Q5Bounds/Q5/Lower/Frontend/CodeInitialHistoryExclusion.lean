import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAllFees
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContains
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRamps
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGround
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionDC
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkReply

/-! # Excluding a forced failure of dependent choice at a shorter ordinal

The old name is available in the graph context. We split the ground rules
between readback from this name, the general mixing lemma, and the short
decision on the target site. -/
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration

theorem mixed : Mixed fullRules := by
  intro n Γ α i h p t η r x C B T C' B' r' x' q Y s old
  obtain ⟨base,general,decision⟩ := splitFees h
  exact s.replies base (s.transport i) s.ramps
    (s.decision decision (s.general general decision)) old

theorem exclusion : DC.Exclusion :=
  ofMixed fullLength inclusion mixed

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
