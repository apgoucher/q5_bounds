import Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope

/-! The common interface between transport of an ordinary formula and transport of the compiled forcing table. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open GraphKit.Table (compile hasF)

/-- A pair of construction continuations is entered sequentially. The cost
is therefore proportional to formula size before compiling the table. -/
def mass : {r : Nat} → HF.Formula r → Nat
  | _, .bot | _, .mem .. | _, .eq .. => 1
  | _, .imp a b => mass a + mass b + 1
  | _, .all a => mass a + 1

private theorem boundMass (a : HF.Formula r) : mass a + 1 ≤ 2^(depth a+1) := by
  induction a with
  | bot | eq | mem => exact le_rfl
  | imp a b l t =>
    have x : 2^(depth a+1) ≤ 2^(max (depth a) (depth b)+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have y : 2^(depth b+1) ≤ 2^(max (depth a) (depth b)+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [mass,depth,pow_succ]
    omega
  | all a l =>
    rw [mass,depth,pow_succ]
    omega

private theorem compileMass (a : HF.Formula r) (p c d s e b : Fin n) (σ : Fin r → Fin n) :
    mass (compile a p c d s e b σ) ≤ mass a * 2^14 := by
  induction a generalizing n with
  | bot | eq | mem => exact of_decide_eq_true rfl
  | imp a b l v =>
    have a₁ := l 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have b₁ := v 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)
    have sm : mass (entry d.succ 0 p.succ) ≤ 512 := of_decide_eq_true rfl
    simp only [compile,mass]
    omega
  | all a l =>
    have a₁ := l p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [compile,mass]
    omega

private theorem smallMass (a : HF.Formula r) (small : depth a ≤ 100) : mass a ≤ 2^101 :=
  (Nat.le_succ _).trans ((boundMass a).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem massOrdinary (a : HF.Formula r) (small : depth a ≤ 100) : mass a ≤ 2^130 :=
  (smallMass a small).trans (by decide)

theorem massRun (a : HF.Formula r) (small : depth a ≤ 100) :
    mass (GraphKit.Table.run a) ≤ 2^130 := by
  unfold GraphKit.Table.run
  exact (compileMass ..).trans (by have := smallMass a small; omega)

end Calc

def Calc.PointTransfer : Prop :=
  ∀ {n r d h} {Γ : List (HF.Formula n)} {e H U V},
    Scope Γ e H U V h → ∀ (A : HF.Formula r) (pt : Fin r),
    depth A ≤ 1024 → r ≤ 1024 → Calc.mass A ≤ 2^130 → ∀ {σ τ : Fin r → Fin n},
    (∀ i, Pf Γ (.mem (σ i) U) h) → (∀ i, Pf Γ (entry e (σ i) (τ i)) h) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Reading Δ (rename f (rel A U σ)) (.mem (f (σ pt)) R) 2200 (h+2^80) →
        Reading Δ (rename f (rel A V τ)) (.mem (f (τ pt)) R') 2200 (h+2^80) →
        Pf Δ .bot d) →
    Pf Γ .bot (max d h + 2^180)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
