import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBlock
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectInput

/-! # From local constructor checks to the mixed row implications -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K get pad)
open Row.Rejection.Trail (Fits done)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {p a b : HF.Formula m}
  {f g : Fin m → Fin n} {S W : Fin n}

private def terminal : Nat → HF.Formula m → HF.Formula m
  | 0, q => q
  | j+1, .imp _ q => terminal j q
  | _, _ => .bot

private theorem introMixed (spine : terminal j p = .imp a b)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Policy.assumptions Δ f j p → Pf Δ (rename g a) 0 → Pf Δ (rename f b) d) :
    Fits Γ (mixed f g j p) (d+2*j+2) := by
  induction j generalizing Γ p with
  | zero =>
    rw [terminal] at spine
    subst p
    rw [mixed]
    exact (done (run (Force.addContext Γ _) trivial (get List.mem_cons_self))).imp
  | succ j ih =>
    cases p with
    | imp l r =>
      rw [terminal] at spine
      rw [mixed]
      have z := Force.addContext Γ (rename f l)
      refine Fits.pad (Fits.imp (ih (Γ:=rename f l::Γ) spine ?_)) (by omega)
      intro Δ e assm hit
      apply run (Force.comp z e) _ hit
      rw [Policy.assumptions]
      have h := e _ List.mem_cons_self
      rw [renameId] at h
      exact ⟨get h,assm⟩
    | _ => cases spine

private theorem mixedSize (f g : Fin m → Fin n) (j : Nat) (p : HF.Formula m) :
    depth (mixed f g j p) = depth p := by
  induction j generalizing p with
  | zero => cases p <;> simp only [mixed,depth,depth_rename]
  | succ j ih => cases p <;> simp only [mixed,depth,depth_rename,ih]

theorem Policy.bodySize (p : Policy) : depth p.body ≤ 282 := by
  have h : depth p.law ≤ 282 := by
    cases p with
    | head => exact headSize.trans (by decide)
    | zero => exact zeroSize.trans (by decide)
    | constant v => exact (constSize v).trans (by decide)
    | tail => exact tailSize.trans (by decide)
    | next => exact nextSize.trans (by decide)
    | neg => exact negSize.trans (by decide)
    | gate g => exact (GateKind.rowSize g).trans (by decide)
    | add => exact Rest.addSize
    | mul => exact Rest.mulSize
    | eq => exact Rest.eqSize
    | lt => exact Rest.ltSize
    | some => exact Rest.someSize
    | all => exact Rest.allSize
  rw [Policy.law,universalsDepth] at h
  omega

private theorem terminalOf (p : Policy) :
    terminal p.count p.body =
    (entryF p.kind (shiftSlots 1 p.width 0) p.code p.stack p.out).imp p.result := by
  cases p <;> rfl

theorem supportedOfInput (rule : ∀ (p : Policy) {m} {Δ : List (HF.Formula m)}
    {g : Fin n → Fin m}, Force.extend g Γ Δ → ∀ ρ : Fin (1+p.width) → Fin m,
      ρ (shiftSlots 1 p.width 0) = g W → p.Input Δ ρ →
      Pf Δ (entryF p.kind (g S) (ρ p.code) (ρ p.stack) (ρ p.out)) 0 →
      Pf Δ (rename ρ p.result) d) : Supports Γ S W (d+200) := by
  intro p m Δ g i ρ τ w s same
  have small : depth (mixed ρ τ p.count p.body) ≤ 2^245 := by
    rw [mixedSize]
    exact p.bodySize.trans (by decide)
  have width : p.count ≤ 25 := by cases p <;> exact of_decide_eq_true rfl
  refine pad (introMixed (d:=d) (terminalOf p) ?_ small) (by omega)
  intro Θ e args hit
  apply rule p (Force.comp i e) ρ w args
  have far : p.code ≠ shiftSlots 1 p.width 0 ∧ p.stack ≠ shiftSlots 1 p.width 0 ∧
      p.out ≠ shiftSlots 1 p.width 0 := by cases p <;> exact of_decide_eq_true rfl
  rw [entryMap,s,←same p.code far.1,←same p.stack far.2.1,←same p.out far.2.2] at hit
  exact hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
