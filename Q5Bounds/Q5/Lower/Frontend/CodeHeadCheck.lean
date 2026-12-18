import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowInput
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise

/-! # Check names for arbitrary ground sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open Hierarchy.FirstHead.CheckLow.Build (allChecks atSetup atClosed availDepth)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing.HeadSite (expanded)

def checkLaw := closedAtInput allChecks

theorem installChecks (b : Background Ω) : Background (checkLaw :: Ω) :=
  b.consClosed (closedAtSetup Hierarchy.FirstHead.CheckLow.Build.atSetup) (by decide) (by decide)

abbrev Checks (Γ : List (HF.Formula n)) := Order.closed n allChecks ∈ Γ

theorem Checks.map (c : Checks Γ) (i : Force.extend f Γ Δ) : Checks Δ :=
  DecoderArithmetic.Values.closedMap i c

theorem atSite {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (Lookup.target (Lookup.site Ω))) Γ)
    (paid : checkLaw ∈ Ω) : Checks Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (Lookup.site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

/-- The new name can be used in all later extensions. No number
or ordinal test on the argument, or name-domain assumption, is needed. -/
theorem withCheck (c : Checks Γ) (x : Fin n) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (checkAt y (f x)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 2 d + 48) :=
  (atClosed x c).exE (go (Order.added (checkAt 0 x.succ) Γ) 0 (get List.mem_cons_self))
    (Order.room ((availDepth x).trans (by decide))) room

theorem same (u : Decide.CheckUnique.Small Γ) (i : Pf Γ (checkAt y x) 0)
    (j : Pf Γ (checkAt z x) 0) : Pf Γ (.eq y z) (2^244) :=
  u (Atoms.EqLogic.keep (fun _ h => h)) x y z (pad i (by decide)) (pad j (by decide))

theorem readCheck (E : Order.EqEnv Γ) (parent : Pf Γ (checkAt z B) 0)
    (a : Pf Γ (Atoms.EqLogic.active w p y z) 512) (room : price Q + 64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f B)) 24 → Pf Δ (checkAt (f y) b) 24 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 1360 d + 48) := by
  have h := Decide.Graph.decode (w:=w) (p:=p) E (pad parent (by decide)) a
  let P := andF (.mem 0 B.succ) (checkAt y.succ 0)
  have k : Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,by unfold P; rw [depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
  exact h.exE (go (Order.added P Γ) 0 k.left.pf k.right.pf)
    (by have := Decide.childDepth y B; unfold Decide.childAt at this; unfold price K; omega) room

theorem putCheck (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (u : Decide.CheckUnique.Small Γ)
    (parent : Pf Γ (checkAt z B) 0) (i : Pf Γ (.mem x B) 512)
    (j : Pf Γ (checkAt y x) 0) : Pf Γ (Atoms.EqLogic.active w p y z) (2^244+1289) :=
  Decide.Graph.realiseAt w p E pair zero u (pad parent (by decide)) i (pad j (by decide))

end Q5Bounds.Frontend.SetProof.HeadForcing
end
