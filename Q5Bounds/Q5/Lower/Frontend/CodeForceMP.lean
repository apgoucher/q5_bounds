import Q5Bounds.Q5.Lower.Frontend.CodeLineGround
import Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-! # Modus ponens for the ground forcing test

Specialise the implication to the original condition. Its membership
in the carrier and the reflexive order entry discharge the two local
premises. The same name tuple then occurs in both translated formulas.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open private atTop atTop_eq read_imp rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three two_map three_map)
open VonNeumannArithmetic (entry)
open RawAccessibleNames (guard)
open private depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {r n m k d : Nat} {F : Ctx} {Γ : Assumptions F}

theorem forceRank (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    formulaRank (read (Restricted.test atomic φ) η) ≤ 362 + 16 * GraphKit.depth φ := by
  apply (read_rank _ _).trans
  have h : GraphKit.depth (Restricted.test atomic φ) ≤ 86 + 4 * GraphKit.depth φ :=
    depth_bound _ _ _ _ _ _
  omega

private theorem renameEntry (f : Fin n → Fin m) (u v w : Fin n) :
    rename f (entry u v w) = entry (f u) (f v) (f w) := rfl

/-- Translation respects a simultaneous change of all four parameters
and all name slots, including identification of two condition slots. -/
theorem renameTranslate (φ : HF.Formula r) (p c d b : Fin n) (σ : Fin r → Fin n)
    (f : Fin n → Fin m) :
    rename f (Restricted.translate atomic φ p c d b σ) =
      Restricted.translate atomic φ (f p) (f c) (f d) (f b) (f ∘ σ) := by
  induction φ generalizing n m with
  | bot => rfl
  | eq | mem =>
    rw [Restricted.translate,Restricted.translate,rename_comp,Atomic.mapFive]
    rfl
  | imp φ ψ ih jh =>
    rw [Restricted.translate,Restricted.translate,rename,rename,rename,rename,
      renameEntry,rename,ih,jh]
    rfl
  | all φ ih =>
    rw [Restricted.translate,Restricted.translate,rename,rename,ih]
    have e : (Fin.cases 0 (Fin.succ ∘ f) : Fin (n+1) → Fin (m+1)) ∘
        Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases 0 (Fin.succ ∘ (f ∘ σ)) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl

private def shifted (φ : HF.Formula r) : HF.Formula (r+5) :=
  Restricted.translate atomic φ 0 (1 : Fin (r+4)).succ (2 : Fin (r+4)).succ
    (3 : Fin (r+4)).succ (Fin.succ ∘ Restricted.slots)

private theorem shiftedAt (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    read (shifted φ) (Fin.cases (η 0) η) = read (Restricted.test atomic φ) η := by
  let f : Fin (r+5) → Fin (r+4) := Fin.cases 0 id
  have e : Fin.cases (η 0) η = η ∘ f := funext (Fin.cases rfl fun _ => rfl)
  rw [e,← read_rename,shifted,renameTranslate]
  rfl

private def body (φ ψ : HF.Formula r) : HF.Formula (r+5) :=
  .imp (.mem 0 (1 : Fin (r+4)).succ)
    (.imp (entry (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ)
      (.imp (shifted φ) (shifted ψ)))

private theorem bodyAt (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    read (body φ ψ) (Fin.cases (η 0) η) =
      (read (.mem 0 1) (two (η 0) (η 1))).imp
      ((read (entry 0 1 2) (three (η 2) (η 0) (η 0))).imp
        ((read (Restricted.test atomic φ) η).imp (read (Restricted.test atomic ψ) η))) := by
  have member : HF.Formula.mem 0 (1 : Fin (r+4)).succ =
      rename (two 0 (1 : Fin (r+4)).succ) (.mem 0 1) := rfl
  have order : entry (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ =
      rename (three (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ) (entry 0 1 2) := rfl
  rw [body,read_imp,read_imp,read_imp,shiftedAt,shiftedAt,member,order,
    read_rename,read_rename,two_map,three_map]
  rfl

private theorem specialiseAt (u : HF.Formula (n+1)) (η : Fin n → Raw F) (x : Raw F)
    (h : Deduction Γ (read (.all u) η) k d) (g : Deduction Γ (guard x) k d) :
    Deduction Γ (read u (Fin.cases x η)) (max k (formulaRank (read (.all u) η)+1)) (d+2) := by
  rw [read_ambient] at h
  have ready := Deduction.allE (b := atTop u η) h x
  rw [atTop_eq] at ready
  have rank : formulaRank (read (.all u) η) = formulaRank (atTop u η) + 2 := by
    rw [read_ambient]
    exact Proof.formulaRank_all _
  exact (ready.mp g).enlarge (by rw [rank]; omega) (by omega)

/-- The only new rank comes from eliminating the outer quantifier. -/
theorem forceMPAt (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F)
    (h : Deduction Γ (read (Restricted.test atomic (.imp φ ψ)) η) k d)
    (a : Deduction Γ (read (Restricted.test atomic φ) η) k d)
    (g : Deduction Γ (guard (η 0)) k d)
    (c : Deduction Γ (read (.mem 0 1) (two (η 0) (η 1))) k d)
    (e : Deduction Γ (read (entry 0 1 2) (three (η 2) (η 0) (η 0))) k d) :
    Deduction Γ (read (Restricted.test atomic ψ) η)
      (max k (formulaRank (read (Restricted.test atomic (.imp φ ψ)) η) + 1)) (d+5) := by
  have hit := specialiseAt (body φ ψ) η (η 0) h g
  rw [bodyAt] at hit
  change Deduction Γ _ (max k (formulaRank (read (.all (body φ ψ)) η)+1)) _
  exact (((hit.mp c).mp e).mp a).enlarge (by omega) (by omega)

/-- The same rule for five references in an arbitrary open context. -/
theorem forceMP (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F)
    (h : Ref Γ (read (Restricted.test atomic (.imp φ ψ)) η))
    (a : Ref Γ (read (Restricted.test atomic φ) η))
    (g : Ref Γ (guard (η 0)))
    (c : Ref Γ (read (.mem 0 1) (two (η 0) (η 1))))
    (e : Ref Γ (read (entry 0 1 2) (three (η 2) (η 0) (η 0)))) :
    Deduction Γ (read (Restricted.test atomic ψ) η)
      (formulaRank (read (Restricted.test atomic (.imp φ ψ)) η)+1) 5 :=
  (forceMPAt φ ψ η (.hyp h) (.hyp a) (.hyp g) (.hyp c) (.hyp e)).enlarge
    (max_le (Nat.zero_le _) le_rfl) le_rfl

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
