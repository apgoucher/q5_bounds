import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
import Q5Bounds.Q5.Lower.Frontend.CodeGroundInduct

/-! # Supplying the comparison laws at the two rank witnesses

Close the second induction over its parameter before extending the
scope. Both induction instances then cross the seven binders with no
parameters to transport.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open Line.Ground (inductionF)
open Foundation (close)
open RawUnion (Idx)
open SetArithmetic (rename)
variable {n d : Nat} {Γ : List (HF.Formula n)}

namespace Order.Compose.Joint.Simple

def laws (Γ : List (HF.Formula n)) :=
  closed n (close (inductionF outer)) ::
  closed n (close (inductionF Ordinals.inner)) ::
  closed n (PureZFCore.sentence .extensionality) :: Γ

theorem inputs (eq : EqEnv Γ) : Inputs (laws Γ) :=
  ⟨((eq.push _).push _).push _, .tail _ (.tail _ (.head _)), .head _, .tail _ (.head _)⟩

end Order.Compose.Joint.Simple

namespace GraphCollect.Assemble.Gap.Early.Index
open Order.Compose.Joint.Simple (laws)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {f : Fin n → Idx frame}

theorem withOrdinals (bound : 2^253+4652 ≤ d) (init : Stored.S scope f Γ d) :
    Stored.S scope f (laws Γ) d := by
  refine ⟨init.live, ?_⟩
  intro p hp
  simp only [laws,List.mem_cons] at hp
  rcases hp with rfl|rfl|rfl|h
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    have a := GroundRules.inductionAt Order.Compose.Joint.Simple.outer (by decide)
      ((Order.Compose.Joint.Simple.claimDepth (0 : Fin 1)).trans (by decide))
    exact Stored.grow (DC.atRanks (a.enlarge (by decide) le_rfl)) ((by decide : _ ≤ 2^253+4652).trans bound)
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    have a := GroundRules.inductionAt Order.Compose.Joint.Ordinals.inner (by decide) (by decide)
    exact Stored.grow (DC.atRanks (a.enlarge (by decide) le_rfl)) bound
  · rw [Order.closed,Line.read_rename,Line.read_ambient,
      show (nm ∘ f) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    exact Stored.grow (DC.atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
      ((by decide : _ ≤ 2^253+4652).trans bound)
  exact init.facts p h

end GraphCollect.Assemble.Gap.Early.Index
end Q5Bounds.Frontend.SetProof
end
