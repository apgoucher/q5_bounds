import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

/-! The ambient reading of the existential middle vertex. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (entry twoStep)
open SetArithmetic (three)
open Force (K Pf get)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {d n : Nat}
  {x y z u v b : Idx F}

def J2 (b x y : Idx F) : Form F :=
  ambient (twoStep 0 1 2) (three (nm b) (nm x) (nm y))

theorem readStep (σ : Fin n → Idx F) (i j k : Fin n) :
    ambient (twoStep i j k) (nm ∘ σ) = J2 (σ i) (σ j) (σ k) := by
  have q : twoStep i j k = SetArithmetic.rename (three i j k) (twoStep 0 1 2) :=
    (Assemble.Gap.stepRename (three i j k) 0 1 2).symm
  rw [q,Local.ambientRename]
  exact congrArg (ambient (twoStep 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

theorem rStep (ρ : VariableRenaming F G) (b x y : Idx F) :
    (J2 b x y).renameFree ρ = J2 (ρ b) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (J2 b x y)).symm ?_
  change inst (ambient (twoStep 0 1 2) (three (nm b) (nm x) (nm y)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (twoStep 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rankStep (b x y : Idx F) : formulaRank (J2 b x y) ≤ 200 :=
  (ambientCost _ _).trans (of_decide_eq_true rfl)

theorem keepStep {P : Form (.raw :: F)} (i : D Γ (J2 b x y) d) :
    D (P :: liftHyps .raw Γ) (J2 (up b) (up x) (up y)) (d+2) := by
  have k := (i.lift .raw).weaken P
  rw [Compose.weaken,rStep] at k
  exact k

theorem putStep (hb : H Γ b d) (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (a : D Γ (J b x y) d) (t : D Γ (J b y z) d) :
    D Γ (J2 b x z) (d+36) := by
  let M : List (HF.Formula 4) := [entry 0 1 2,entry 0 2 3]
  let σ : Fin 4 → Idx F := Fin.cases b (three x y z)
  have e : Pf M (twoStep 0 1 3) 36 :=
    Assemble.Gap.introStep (y:=2) (d:=0) (h:=0) (get (.head _)) (get (.tail _ (.head _)))
  have s : S Γ σ M d := by
    have h : ∀ i, H Γ (σ i) d :=
      Fin.cases hb (Fin.cases hx (Fin.cases hy (Fin.cases hz fun i => i.elim0)))
    refine ⟨h,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [M,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [readEntry]; exact a
    · rw [readEntry]; exact t
  have r := e.transport le_rfl s
  rw [Line.read_ambient,readStep] at r
  exact r

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
