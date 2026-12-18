import Q5Bounds.Q5.Lower.Frontend.CodeSetInput

/-! # Retaining the input number in the return context

Move the arithmetic deduction across the eleven setup fields. The six
formulas at the front of the return context only require weakening. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish

theorem liftInput {F : Ctx} {Γ : Assumptions F} {k d : Nat}
    (B : Ctx) (i : Variable F Kind.num) {p : HF.Formula 1}
    (h : Deduction Γ (Line.read p (fun _ => name i)) k d) :
    Deduction (Telescope.extend Γ B) (Line.read p (fun _ => name (GraphKit.after B i))) k (d+B.length) := by
  induction B with
  | nil => exact h
  | cons s B ih =>
    rw [Line.read_ambient] at ih ⊢
    have t := ih.lift s
    rw [Link.Accept.Natural.shift] at t
    exact t

theorem returnNumber
    (transfer : Deduction start (Line.read Link.Accept.transferF Fin.elim0) 16384 16384) :
    Deduction (returned Link.kept) (Line.read (VonNeumannArithmetic.number 0)
      (fun _ : Fin 1 => name z)) (2^256) (2^255) := by
  have h := Link.Accept.numberAtInput (Link.Accept.Natural.membershipStep transfer)
  have t := liftInput fields Link.Accept.input (p := VonNeumannArithmetic.number 0) h
  exact ((((((t.weaken _).weaken _).weaken _).weaken _).weaken _).weaken _).enlarge
    (by decide) (by decide)

end Q5Bounds.Frontend.SetProof
end
