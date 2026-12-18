import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique
import Q5Bounds.Q5.Lower.Frontend.CodeCheckTagPairs
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTight

/-! # A singleton has a unique value, by Extensionality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient levelFormula)
open Line.Ground (inductionF)
open RawUnion (Idx)
open SetArithmetic (rename)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open GraphKit (singleFormula)
open VonNeumannArithmetic (doubleton)
open Force (Pf get ap)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Order.Compose (Goal done)
open private Decide.Graph.doubleIncl from Q5Bounds.Q5.Lower.Frontend.CodeCheckTagPairs

private theorem singleEq {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (a : Pf Γ (doubleton s s u) 0) (b : Pf Γ (doubleton s s v) 0) : Pf Γ (.eq u v) 59 := by
  have l : Pf (Γ.map (rename Fin.succ)) (doubleton s.succ s.succ u.succ) 0 := a.subst Fin.succ
  have r : Pf (Γ.map (rename Fin.succ)) (doubleton s.succ s.succ v.succ) 0 := b.subst Fin.succ
  have both := ((done (Decide.Graph.doubleIncl l r 0)).leftRight (done (Decide.Graph.doubleIncl r l 0))).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem singleLaw {Γ : List (HF.Formula 0)}
    (q : closed 0 (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (univalent singleFormula) 75 := by
  let L := doubleton (2 : Fin 3) 2 1
  let R := doubleton (2 : Fin 3) 2 0
  let Δ := R :: L :: (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ))
  have ext : closed 3 (PureZFCore.sentence .extensionality) ∈ Δ :=
    .tail _ (.tail _ ((Order.Compose.up _ ) _ ((Order.Compose.up _) _ ((Order.Compose.up Γ) _ q))))
  have p := singleEq (s:=2) (u:=1) (v:=0) ext (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  refine (show Order.Compose.Goal Γ (univalent singleFormula) 75 from ?_) (of_decide_eq_true rfl)
  apply Order.Compose.Goal.all
  apply Order.Compose.Goal.all
  apply Order.Compose.Goal.all
  exact (done p).imp.imp

open private levelLaws levelInputs from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnique

theorem DC.singleUnique : D scope (ambient (univalent singleFormula) Fin.elim0) (ceiling-1000000) := by
  have h := singleLaw (Γ:=levelLaws) (.tail _ (.head _))
  have v := h.transport le_rfl levelInputs
  rw [Line.read_ambient, show nm ∘ (Fin.elim0 : Fin 0 → Idx frame) = Fin.elim0 from funext fun i => i.elim0] at v
  exact Stored.grow v

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index
end
