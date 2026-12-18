import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCase
import Q5Bounds.Q5.Lower.GraphCertificate

/-! # Registering the initial stage tests on the collected graph

The stage reflection, regularity and operation laws use existing entries
of the single critical test bundle. The finite list keeps their order
explicit for the subsequent pure set proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit
open Q5Bounds.DoughertyJech.Embeddings
open Source.Forcing Source.Forcing.Realize
open private GraphKit.resultDepth from Q5Bounds.Q5.Lower.GraphCertificate

def ops : List Clause :=
  [Clause.move GraphKit.between, .move (ex (.imp stageCase .bot)),
    .reflect (.imp stageCase .bot), .move (boundedBy (.imp stageCase .bot)),
    .move Orders.badF, .move Orders.valueF, .move (entry 0 1 2 : HF.Formula 3),
    .move Orders.above, .move (Relations.subF 0 1 : HF.Formula 2)] ++
  ([.bot,.imp,.eq,.mem,.all,.first,.lift,.const] : List Relations.Basic).map
    (fun op => Clause.move (Relations.resultF op 0 1 2 3 : HF.Formula 4))

private theorem inGap {t : Test} (h : t ∈ Orders.regularTests ++ stageTests) :
    t ∈ standard Critical.requests :=
  Critical.inLift (.tail _ (List.mem_append_right _
    (List.mem_append_right _ (.tail _ h))))

private theorem inInitial {t : Test} (h : t ∈ initialTests) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

private theorem inRegular {t : Test} (h : t ∈ Orders.regularTests) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_left _ h)

private theorem inCertificate {t : Test} (h : t ∈ certificateMoves) :
    t ∈ standard Critical.requests :=
  inGap (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem failureDepth : depth (.imp stageCase .bot) ≤ 501 := by
  have := Critical.caseDepth
  rw [depth,depth]
  omega

theorem initialLaw (q : Clause) (h : q ∈ ops) :
    Stored.D opened (atGraph .here q.law) (2^253+100) := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact moveAt _ (by decide) (by decide) (inInitial (.head _))
    · exact moveAt _ (by decide) (by rw [depth_ex]; have := failureDepth;omega)
        (inInitial (.tail _ (.head _)))
    · exact (reflectVia (P:=.imp stageCase .bot) (failureDepth.trans (by decide))
        (inInitial (.tail _ (.tail _ (.head _))))).enlarge le_rfl (by decide)
    · exact moveAt _ (by decide) (by
        rw [boundedBy,depth_ex,depth_and,depth,depth_rename]
        have := failureDepth
        omega) (inInitial (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact moveAt _ (by decide) (by decide +kernel) (inRegular (.tail _ (.head _)))
    · exact moveAt _ (by decide) (by decide +kernel) (inRegular (.tail _ (.tail _ (.head _))))
    · exact moveAt _ (by decide) (by decide +kernel)
        (inRegular (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact moveAt _ (by decide) (by decide +kernel)
        (inRegular (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact moveAt _ (by decide) (by decide) (inCertificate (.head _))
  · obtain ⟨op,hop,rfl⟩ := List.mem_map.mp h
    exact moveAt _ (by decide) ((GraphKit.resultDepth op).trans (by decide))
      (inCertificate (.tail _ (List.mem_map_of_mem (f:=opTest) hop)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
