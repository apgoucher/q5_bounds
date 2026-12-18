import Q5Bounds.Q5.Lower.Frontend.CodeLinkGoal

/-! # Using a block of guarded set witnesses

The first slot is the most recently opened name. Each slot has a
guard reference in the open context. A proof in that context may use
all the witnesses, provided the final conclusion belongs to the old
context. Closing each slot costs at most 24 levels of height.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open ScopeTransfer (slots slot)
open Proof
open private guarded liftRef from Q5Bounds.Q5.Lower.Frontend.CodeLinkSupply
open private cap_guard oppose Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.finish from Q5Bounds.Q5.Lower.Frontend.CodeLinkBind
open private one from Q5Bounds.Q5.Lower.Frontend.CodeLinkScope

variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat}

def witness (F : Ctx) (n : Nat) (i : Fin n) : Raw (slots n ++ F) :=
  .fvar (GraphKit.before F (slot n i))

def guardRef (Γ : Assumptions F) (n : Nat) (i : Fin n) :
    Ref (guardedScope Γ n) (guard (witness F n i)) :=
  guarded Γ n i

/-- The body of the existential is the newest assumption. The guards
of the individual witnesses remain available below it. -/
theorem guardAt (Γ : Assumptions F) (n : Nat) (p : Form (slots n ++ F)) (i : Fin n) :
    Deduction (p :: guardedScope Γ n) (guard (witness F n i)) 0 0 :=
  .hyp (.there (guardRef Γ n i))

def blockRef {q : Form F} (r : Ref Γ q) : (n : Nat) →
    Ref (guardedScope Γ n) (Telescope.lift q (slots n))
  | 0 => r
  | n+1 => .there (liftRef (blockRef r n))

/-- A previously derived fact can be lifted over all the fresh names
and guards without repeating its derivation. -/
theorem liftInto {q : Form F} (h : Deduction Γ q k d) (n : Nat) :
    Deduction (guardedScope Γ n) (Telescope.lift q (slots n)) k (d+2*n) := by
  induction n with
  | zero => exact h.enlarge le_rfl (by omega)
  | succ n ih =>
    exact ((ih.lift .raw).weaken (guard top)).enlarge le_rfl (by omega)

/-- Transform the open body using any of its guards, then bind the
result with ordinary raw existential quantifiers. -/
theorem moveGuarded (n : Nat) (p q : Form (slots n ++ F))
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 + 8*n ≤ k)
    (body : (∀ i, Deduction (p :: guardedScope Γ n) (guard (witness F n i)) 0 0) →
      Deduction (p :: guardedScope Γ n) q k d) :
    Deduction (guardedEx F n p :: Γ) (Telescope.witnesses F (slots n) q) k (d+24*n) :=
  moveBlock n p q low hp hq (body (guardAt Γ n p))

private theorem discharge {p : Form (.raw :: F)} {q : Form F}
    (hp : formulaRank p + 20 ≤ k) (hq : formulaRank q + 20 ≤ k) (low : 50 ≤ k)
    (body : Deduction (p :: guard top :: liftHyps .raw Γ) (q.weakenFree Kind.raw) k d) :
    Deduction (quantified p :: Γ) q k (d+24) := by
  let no := (q.weakenFree Kind.raw).neg
  have y := (((body.intro.intro.weaken no).weaken (guard top)).weaken p).mp
      (Deduction.hyp (.there .here)) |>.mp (Deduction.hyp .here)
  have z := oppose y (.there (.there .here))
  have n := Deduction.allI (s := Kind.raw) (Γ := q.neg :: Γ) z.intro.intro
  apply (Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.finish n).enlarge
  · simp only [formulaRank_weaken,formulaRank_all,formulaRank,cap_guard]
    omega
  · simp only [Nat.zero_max]; omega

/-- Eliminate the guarded block directly. The conclusion is lifted only
inside the open body and never binds a witness. -/
theorem closeBlock (n : Nat) (p : Form (slots n ++ F)) (q : Form F)
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 ≤ k)
    (body : Deduction (p :: guardedScope Γ n) (Telescope.lift q (slots n)) k d) :
    Deduction (guardedEx F n p :: Γ) q k (d+24*n) := by
  induction n generalizing d with
  | zero => exact body.enlarge le_rfl (by omega)
  | succ n ih =>
    change Form (.raw :: (slots n ++ F)) at p
    change formulaRank p + 20 + 8*(n+1) ≤ k at hp
    have small : formulaRank (Telescope.lift q (slots n)) + 20 ≤ k := by
      rw [Telescope.rank_lift]
      exact hq
    have inner := discharge (Γ := guardedScope Γ n) (p := p)
      (by omega) small (by omega) body
    have rank := one (p := p)
    exact (ih (quantified p) (by omega) (by omega) inner).enlarge le_rfl (by omega)

/-- Cut a proof of the guarded existential against its open body. -/
theorem useBlock (n : Nat) (p : Form (slots n ++ F)) (q : Form F)
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 ≤ k)
    (producer : Deduction Γ (guardedEx F n p) k e)
    (body : Deduction (p :: guardedScope Γ n) (Telescope.lift q (slots n)) k d) :
    Deduction Γ q k (max e (d+24*n+1)+1) := by
  apply (producer.cut (closeBlock n p q low hp hq body)).enlarge _ le_rfl
  have bound := (ranks n p).1
  rw [formulaRank]
  omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
