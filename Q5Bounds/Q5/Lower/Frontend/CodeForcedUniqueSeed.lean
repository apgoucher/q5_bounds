import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueBase
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # The forced inductive set in an arbitrary verifier extension

Use the family already constructed for numerical decisions. Its live
name U is forced inductive below every condition, which refutes any
forced universal denial of the existence of such a name. The two
ground witnesses W and U can then be discharged together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth_and)
open Force Decide
open Decide.Numericity (CheckRules)
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}

open Prepared (telescope openBlock shiftSlots telescopeDepth)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Decide.Family.atNumber Decide.Family.pair Decide.Family.bound
  from Q5Bounds.Q5.Lower.Frontend.CodeCheckFamily
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

attribute [local irreducible] Force.tr

private def test : HF.Formula 1 := LaverWA0.VonNeumannArithmetic.inductiveSet 0

/-- The final parameter of Decide.ind is unused. Discard it for the
    closed sentence asserting existence of the inductive set. -/
private theorem assigned (U q : Fin n) (σ : Fin 0 → Fin n) :
    tr w q (Fin.cases U σ) test = tr w q (env U q) ind := by
  rw [show ind = rename (fun _ : Fin 1 => (0 : Fin 2)) test from rfl,Force.trRename]
  have h : Fin.cases U σ = env U q ∘ (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [h]

private theorem witness {U : Fin n} (L : Laws Γ w) (p : Fin n)
    (live : Pf Γ (named w U) 512) (family : InductiveAt Γ w U) :
    Pf Γ (tr w p Fin.elim0 NumberSetup.seed) (2^247+20) := by
  refine belowI (a:=.all (N test)) (b:=.bot) (d:=2^247+10)
    (NumberSetup.seedDepth.le.trans (by decide)) ?_
  intro m Δ f i q vq _ no
  have u := family i q q vq
  rw [← assigned (σ:=f ∘ Fin.elim0)] at u
  have l : Pf Δ (named (w.map f) (f U)) 512 := carry i live
  have refl := Force.self (Force.Laws.map L i) (pad vq (by decide))
  unfold tr
  exact forbid (u:=test) (by decide +kernel) no l vq refl u

private theorem openFamily (h : Pf Γ (telescope n 2 (Decide.Family.pair w)) T)
    (r : CheckRules Γ w) (s : GroundNaturals Γ) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 NumberSetup.seed) (2^247+119) := by
  let g := shiftSlots n 2
  let D := Decide.Family.pair w :: Γ.map (rename g)
  have i : Force.extend g Γ D := fun _ a => .tail _ (List.mem_map_of_mem a)
  have b := Decide.Family.bound w
  have size : price (telescope n 2 (Decide.Family.pair w)) + 64 ≤ K := by unfold price K; omega
  rw [telescopeDepth] at b
  have cap : price (Decide.Family.pair w) ≤ K := by unfold price K; omega
  have inn : price (andF (numbers (1 : Fin (n+2))) (checkAt 0 1)) ≤ K := by
    rw [Decide.Family.pair,depth_and] at b
    unfold price K
    omega
  have given : Pf D (Decide.Family.pair w) 0 := get List.mem_cons_self
  have right := given.right cap
  have k : FamilyRules D (w.map g) 0 1 :=
    ⟨s.map i,r.map i,right.left inn,right.right inn⟩
  have a : InductiveAt D (w.map g) 0 := forceInd successorLaw k.checks.data k.zero k.step
  have live : Pf D (named (w.map g) 0) 512 := pad (given.left cap) (by decide)
  have u : Pf D (rename g (tr w p Fin.elim0 NumberSetup.seed)) (2^247+20) := by
    rw [tr,Line.Ground.renameTranslate,
      show g ∘ Fin.elim0 = Fin.elim0 from funext (fun j => j.elim0)]
    have result := witness k.checks.data.order (g p) live a
    unfold tr at result
    exact result
  have small := lowTr (a:=NumberSetup.seed) w p Fin.elim0 (NumberSetup.seedDepth.le.trans (by decide))
  exact openBlock (m:=2) (u:=Decide.Family.pair w) (v:=tr w p Fin.elim0 NumberSetup.seed) h u size
    (by unfold price K; omega)

variable {Ω : List (HF.Formula 1)}

theorem seed {g : Fin 12 → Fin n} (a : Atoms.Equation.Instances Ω)
    (i : Force.extend g (atSite (setupTheory Ω)) Γ) (p : Fin n) :
    Pf Γ (tr (progressSite.map g) p Fin.elim0 NumberSetup.seed) (2^247+119) := by
  have F := setupFamily Ω
  exact openFamily (Decide.Family.atNumber F i p) ((setupChecks a F).map i)
    ((setupGround Ω).map i) p

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
