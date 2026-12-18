import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPath
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionGround
import Q5Bounds.Choice.LongPaths

/-! # The bounded name for the path

At index i accept b when a path through the earlier indices admits
b as its next least-listed move. Use the same formula at every length.
The forced pair test in the filter allows any equivalent pair name.
The bounding set provides one concrete pair name for every required row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt)
open GraphKit (depth depth_and depth_ex depth_rename)
open DC.First
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Test Table)
open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)
open Q5Bounds.Choice.SetForcing
open private Paths.pathF Paths.pickF from Q5Bounds.Choice.LongPaths
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b z r c η Y B F S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

/-- Slots are the checked ordinal, its value, the range, the rule,
the listing graph and the checked length of the listing. -/
def nextF : HF.Formula 6 :=
  ex (andF (Paths.pathF 3 4 6 5 0 1) (Paths.pickF 3 4 6 5 0 2))

theorem nextDepth : depth nextF ≤ 76 := by decide +kernel

def slots (i b Y B F S : Fin n) : Fin 6 → Fin n :=
  Fin.cases i (Fin.cases b (Fin.cases Y (three B F S)))

def nextAt (w : Site n) (p i b Y B F S : Fin n) :=
  tr p w.carrier w.order (slots i b Y B F S) nextF

theorem slotsMap (f : Fin n → Fin m) :
    f ∘ slots i b Y B F S = slots (f i) (f b) (f Y) (f B) (f F) (f S) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))

theorem nextMap (f : Fin n → Fin m) :
    rename f (nextAt w p i b Y B F S) =
      nextAt (w.map f) (f p) (f i) (f b) (f Y) (f B) (f F) (f S) := by
  unfold nextAt tr
  rw [renameAtomic,slotsMap]
  rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
