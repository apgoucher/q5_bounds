import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankOrdinal
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdInduct
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdLeft

/-! # Supplying both ordinal rank laws in the same seven-slot context

Transport the closed induction proof first. The rank laws then need no
free representatives when installed in the seven-slot assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open RawUnion (Idx)
open Order.Compose
open SetArithmetic (rename)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private rankLaws rankEnv rankInputs from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique

private theorem rankIdentity :
    Stored.D scope (ambient (.all (Rho.F 0)) Fin.elim0) (2^253+6150) := by
  let X := Order.closed 0 (Line.Ground.inductionF (Rho.F 0))
  have supply : Stored.S scope (Fin.elim0 : Fin 0 → Idx frame) (X :: rankLaws)
      (2^253+4650) := by
    refine ⟨rankInputs.live, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · rw [show X = Order.closed 0 _ from rfl, Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) ∘
          (Fin.elim0 : Fin 0 → Fin 0) = Fin.elim0 from funext fun i => i.elim0]
      have i := Hierarchy.inductionGround (Rho.F 0) ((Rho.fSize _).trans (by decide))
      exact atRanks (i.enlarge (by decide) le_rfl)
    exact rankInputs.facts p h
  have law := Rho.fixed Rho.fixedPoint Rho.contained (rankEnv.push X)
    (.tail _ (.tail _ (.head _))) (.head _)
  have h := law.transport le_rfl supply
  rw [Line.read_ambient,show (nm ∘ (Fin.elim0 : Fin 0 → Idx frame)) = Fin.elim0
    from funext fun i => i.elim0] at h
  exact h

theorem rawOrd : ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧
    Force.Pf Θ (.all (Rho.value 0)) 0 ∧ Force.Pf Θ (.all (Rho.F 0)) 0 := by
  let laws : List (HF.Formula 7) :=
    [Order.closed 7 (.all (Rho.value 0)), Order.closed 7 (.all (Rho.F 0))]
  refine ⟨laws,by decide,by decide +kernel, ⟨liveSeven, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0
          from funext fun i => i.elim0]
      exact Stored.grow rankOrdinal
    · rw [Order.closed,Line.read_rename,Line.read_ambient,
        show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0
          from funext fun i => i.elim0]
      exact Stored.grow rankIdentity
  · have v : Force.Pf laws (Order.closed 7 (.all (Rho.value 0))) 0 := Force.get (.head _)
    rw [Order.closed,rename,Rho.renValue] at v
    exact v
  · have i : Force.Pf laws (Order.closed 7 (.all (Rho.F 0))) 0 := Force.get (.tail _ (.head _))
    rw [Order.closed,rename,Rho.renF] at i
    exact i

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
