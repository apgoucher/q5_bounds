import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite

/-! # Order fields from the pointwise forcing laws

The reflexive and transitive tests quantify over new conditions.
The weakening property of the forcing site allows those slots to
be chosen before instantiating its local laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction CodeInduction.ForcedFinish
open Force (Site)
variable {n : Nat} {Γ : List Form}

private theorem fresh {Δ : List (HF.Formula n)} {w : Site n} (h : Force.Laws Δ w) :
    Force.Laws (Δ.map (rename Fin.succ)) (w.map Fin.succ) :=
  h.map fun _ hu => List.mem_map_of_mem hu

private theorem reverse {Δ : List (HF.Formula n)} {a b c t : HF.Formula n}
    (h : Deriv Δ (.imp c (.imp b (.imp a t))) K Force.T)
    (cap : price (.imp a (.imp b (.imp c t))) ≤ K) :
    Deriv Δ (.imp a (.imp b (.imp c t))) K (Force.T+9) := by
  have lifted : Deriv (c :: b :: a :: Δ) (.imp c (.imp b (.imp a t))) K Force.T :=
    h.weaken fun _ hu => .tail _ (.tail _ (.tail _ hu))
  have g := ((lifted.mp (.hyp List.mem_cons_self)).mp
    (.hyp (.tail _ List.mem_cons_self))).mp (.hyp (.tail _ (.tail _ List.mem_cons_self)))
  apply g.impI.impI.impI.enlarge
  · simp only [price,depth] at cap ⊢; omega
  · decide

theorem orderTests (h : Force.Laws Γ ⟨1,2,3⟩) :
    Proof Γ reflexive H ∧ Proof Γ transitive H := by
  constructor
  · have a := (Force.Laws.here (fresh h)).refl 0
    exact (a.allI (Δ:=Γ)).enlarge (by decide +kernel) (by decide)
  · have t := (Force.Laws.here (fresh (fresh (fresh h)))).trans 2 1 0
    have g := reverse t (by decide +kernel)
    exact g.allI.allI.allI.enlarge (by decide +kernel) (by decide)

theorem conditionEdge (r : Proof Γ reflexive H) (p : Proof Γ valid 192) :
    Proof Γ self (H+3) := by
  have r' : Deriv Γ (.all (.imp (.mem 0 2) (entry 3 0 0))) K H := r
  have a : Proof Γ (.imp valid self) (H+2) :=
    (r'.allE 0).enlarge (by decide +kernel) le_rfl
  exact (a.mp p).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Prepare
end
