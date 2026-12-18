import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLow

/-! # Rank, level and singleton at the same seven names

Each block supplies uniqueness in the ambient structure and the two
registered tests at graph slot zero. The three blocks share the original
assignment and the same equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open GraphKit (depth rankFormula levelFormula singleFormula)
open SetArithmetic (rename)
open Measure.Pinned (registered)
open Force (get)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput

private def functionLaws (P : HF.Formula 2) : List (HF.Formula 7) :=
  [rename Fin.elim0 (univalent P), registered 0 (.move P), registered 0 (.reflect P)]

private theorem atSeven {P : HF.Formula 2} (r : AvailableFunction P) (u : TightAt P) :
    Stored.S scope seven (functionLaws P) (2^253+2^243) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [functionLaws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [Local.ambientRename, show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) =
      Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow u
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate r.move)
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow r.pull))

private theorem fromLaws {P : HF.Formula 2} {Θ : List (HF.Formula 7)}
    (eq : Order.EqEnv Θ) (sz : depth P ≤ 574)
    (inc : ∀ p ∈ functionLaws P, p ∈ Θ) : FunctionAt Θ 0 P :=
  ⟨eq,sz,get (inc _ (.head _)),get (inc _ (.tail _ (.head _))),
    get (inc _ (.tail _ (.tail _ (.head _))))⟩

theorem rawFunctions : ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧
    FunctionAt Θ 0 rankFormula ∧ FunctionAt Θ 0 levelFormula ∧ FunctionAt Θ 0 singleFormula := by
  let Θ := (functionLaws rankFormula ++ functionLaws levelFormula ++
    functionLaws singleFormula) ++ Stored.theory 7
  have eq : Order.EqEnv Θ := (Stored.env 7).weaken (fun _ h => List.mem_append_right _ h)
  refine ⟨Θ,by decide,by decide +kernel, ⟨liveSeven,?_⟩, fromLaws eq (by decide +kernel) ?_,
    fromLaws eq (by decide +kernel) ?_, fromLaws eq (by decide +kernel) ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with t|t
      · rcases List.mem_append.mp t with i|i
        · exact (atSeven ranksRegistered rankTight).facts p i
        · exact (atSeven levelsRegistered levelUniqueLow).facts p i
      · exact (atSeven singletonRegistered singleUniqueLow).facts p t
    · exact (Stored.init eqLaws (by decide) seven liveSeven).facts p h
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
