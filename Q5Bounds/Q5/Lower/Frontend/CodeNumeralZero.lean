import Q5Bounds.Q5.Lower.Frontend.CodeNumeralQuotient
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccBase

/-! # The literal owner of the guarded numerals contains the empty ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open VonNeumannArithmetic (andF ex empty)
open Line (read)
open RawEventualStage (numeralLaw)

def zeroPart : HF.Formula 1 := ex (andF (empty 0) (.mem 0 1))

private theorem first {w : Raw F}
    (u : Deduction Γ (guard (nu Root.zero)) 512 512)
    (e : Deduction Γ (read (empty 0) (fun _ : Fin 1 => nu Root.zero)) 8192 8192)
    (t : Deduction Γ (quotientMember (nu Root.zero) w) 16000 16020) :
    Deduction Γ (read zeroPart (fun _ => w)) 32768 32768 := by
  let ρ : Fin 2 → Raw F := Fin.cases (nu Root.zero) (fun _ : Fin 1 => w)
  have a : Deduction Γ (read (empty 0) ρ) 32768 8192 := by
    rw [show VonNeumannArithmetic.empty (0 : Fin 2) = SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.empty (0 : Fin 1)) from rfl,
      Line.read_rename]
    exact e.enlarge (by decide) le_rfl
  have b : Deduction Γ (read (.mem 0 1) ρ) 32768 16020 := by
    rw [Line.read_ambient]
    exact t.enlarge (by decide) le_rfl
  have paired := Line.CheckChild.pairI (by decide +kernel) a b
  have h := Line.CheckChild.exI (p:=andF (empty 0) (.mem 0 1))
    (ρ:=fun _ : Fin 1 => w) (x:=nu Root.zero) (by decide +kernel)
    (u.enlarge (show 512 ≤ 32768 by decide) le_rfl) paired
  exact h.enlarge le_rfl (by decide)

theorem zero : Deduction branch (read zeroPart (fun _ => top)) 32768 32768 := by
  have l : Ref branch (numeralLaw _) := .there (Numeric.shift .raw Link.Accept.law)
  have g : Deduction branch (guard (nu Root.zero)) 512 512 :=
    (Calibrate.guard_zero l).enlarge (by decide) (by decide)
  have p := ((Quot.Compose.liftPairs .raw pairsStart).weaken (members top)).enlarge
    le_rfl (by decide : 126 + 1 + 1 ≤ 148)
  have b := memberOfName Root.zero .here (Γ:=branch) .here g
  exact first g (Link.Accept.emptyNumeral l (by decide)) (quotient p (by decide) (by decide) b)

theorem closeInduction
    (s : Deduction branch (Link.Accept.Natural.closed top) (2^250) (2^250)) :
    Deduction branch (Positive.closed top) (2^252) (2^252) := by
  have step : Deduction branch (read Link.Accept.Natural.closedF (fun _ => top))
      (2^250) (2^250) := by
    rw [Line.read_ambient]
    exact s
  have together := Line.CheckChild.pairI (by decide +kernel)
    (zero.enlarge (by decide : 32768 ≤ 2^250) le_rfl) step
  exact together.enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
