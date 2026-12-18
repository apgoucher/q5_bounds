import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

/-! # Replacing a history by an equal one

An equality of histories suffices for both the sequence formula and
the input slot of the next move. Keep all the other slots unchanged.
The actual successor already belongs to the target name. -/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad ap)
open DC.First
open GraphKit (depth)
open Q5Bounds.Choice (seqFormula)
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x i X Y T U B : Fin n}

private theorem leaf {σ : Fin 4 → Fin n} {d : Nat} (h : Pf Γ (memAt w p (σ 0) (σ 3)) d) :
    Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem transferHistory (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X T) (2^241)) (eq : Pf Γ (eqAt w p T U) (2^246)) :
    Pf Γ (History w p i X U) (2^248) := by
  have b := pad (ap (C.A.here.refl p i) vp) (show _ ≤ 2^246+4 by decide)
  have c := pad (ap (C.A.here.refl p X) vp) (show _ ≤ 2^246+4 by decide)
  have same : EqualAt Γ w p (three T i X) (three U i X) (2^246+4) :=
    ⟨Fin.cases (pad eq (by decide)) (Fin.cases b (Fin.cases c fun j => j.elim0)),
     Fin.cases (Short.Inject.flipEq C.A vp eq) (Fin.cases b (Fin.cases c fun j => j.elim0))⟩
  have sz : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer C.A vp (by decide) sz) hist) (by omega)

local notation "H" => (2^249+2^247+2^241)

theorem emitNext (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p x Y) (2^247+64)) (l : Pf Γ (Link w p B U x) (2^248+2^245))
    (eq : Pf Γ (eqAt w p U T) H) :
    Pf Γ (tr p w.carrier w.order (three B T Y) Coverage.nextF) (2^249+2^247+2^242) := by
  have b := pad (ap (C.A.here.refl p B) vp) (show _ ≤ H+4 by decide)
  have c := pad (ap (C.A.here.refl p x) vp) (show _ ≤ H+4 by decide)
  have same : EqualAt Γ w p (three B U x) (three B T x) (H+4) :=
    ⟨Fin.cases b (Fin.cases (pad eq (by decide)) (Fin.cases c fun j => j.elim0)),
     Fin.cases b (Fin.cases (Short.Inject.flipEq C.A vp eq) (Fin.cases c fun j => j.elim0))⟩
  have sz : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have yes : Pf Γ (Link w p B T x) (H+9000) :=
    pad (ap (same.transfer C.A vp (by decide) sz) l) (by omega)
  let σ : Fin 4 → Fin n := Fin.cases x (three B T Y)
  unfold Coverage.nextF
  refine pad (forceEx (φ:=andF (.mem 0 3) (entry 1 2 0)) (d:=H+10600)
    (i:=x) C.O vp .arrow (by decide +kernel) ?_) (by decide)
  refine forceBoth (σ:=σ) (P:=.mem 0 3) (S:=entry 1 2 0) (d:=2^247+64) (e:=H+9000)
    C.A C.O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) (leaf (σ:=σ) mem) ?_
  rw [show entry (1:Fin 4) 2 0 = rename (three 1 2 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
