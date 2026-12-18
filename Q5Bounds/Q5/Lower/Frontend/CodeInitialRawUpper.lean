import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFirstLevel

/-! # Reindex the level computation in the seven-name context

The earlier level argument used the two names L and its rank. Send those
slots to 3 and 5. All its input formulas then read exactly as before.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open LaverWA0
open CodeInduction CodeInduction.Quot
open SetArithmetic (rename two)
open Force (get)
open Order.Compose.Enclose (Upper)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private inputs frameTheory sites proofInputs
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexIdentify

private theorem originalUpper : Upper frameTheory 0 := by
  have eq : Order.EqEnv frameTheory :=
    (Stored.env 2).weaken fun _ i => List.mem_append_right _ i
  exact ⟨eq,
    get (.head _),
    get (.tail _ (.head _)),
    get (.tail _ (.tail _ (.head _))),
    get (.tail _ (.tail _ (.tail _ (.head _)))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩

theorem rawUpper :
    ∃ Θ : List (HF.Formula 7), Θ.length ≤ 128 ∧ (∀ p ∈ Θ, price p ≤ Force.K) ∧
    Stored.S scope seven Θ (2^253+2^243) ∧ Upper Θ 3 := by
  let f := two (3 : Fin 7) 5
  let Θ := frameTheory.map (rename f)
  have i : Force.extend f frameTheory Θ := fun _ h => List.mem_map_of_mem h
  refine ⟨Θ,by decide,by decide +kernel,⟨liveSeven,?_⟩,originalUpper.map i⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have eq : (nm ∘ seven) ∘ f = nm ∘ sites :=
    funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))
  rw [Line.read_rename,eq]
  exact Stored.grow ((proofInputs firstTrans levelUniqueLow singleUniqueLow).facts q hq)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
