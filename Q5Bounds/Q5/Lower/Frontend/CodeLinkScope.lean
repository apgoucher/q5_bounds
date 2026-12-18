import Q5Bounds.Q5.Lower.Frontend.CodeLinkBind

/-! # Transporting a finite block of hereditary names into the frontend -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open ScopeTransfer (slots)
open Proof
open private price from Q5Bounds.Q5.Lower.Frontend.CodeLinkBind
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}

def guardedScope (Γ : Assumptions F) : (n : Nat) → Assumptions (slots n ++ F)
  | 0 => Γ
  | n+1 => guard top :: liftHyps .raw (guardedScope Γ n)

def guardedEx (F : Ctx) : (n : Nat) → Form (slots n ++ F) → Form F
  | 0, p => p
  | n+1, p => guardedEx F n (quantified p)

private theorem guard_rank (x : Raw F) : formulaRank (guard x) = 11 := rfl

private theorem one {p : Form (.raw :: F)} :
    formulaRank (quantified p) ≤ max 12 (formulaRank p) + 8 := by
  simp only [quantified,formulaRank_all,formulaRank,guard_rank]
  omega

theorem moveBlock (n : Nat) (p q : Form (slots n ++ F))
    (low : 64 + 8*n ≤ k) (hp : formulaRank p + 20 + 8*n ≤ k)
    (hq : formulaRank q + 20 + 8*n ≤ k)
    (body : Deduction (p :: guardedScope Γ n) q k d) :
    Deduction (guardedEx F n p :: Γ) (Telescope.witnesses F (slots n) q) k (d+24*n) := by
  induction n generalizing d with
  | zero => exact body.enlarge le_rfl (by omega)
  | succ n ih =>
    change Form (.raw :: (ScopeTransfer.slots n ++ F)) at p q
    change formulaRank p + 20 + 8*(n+1) ≤ k at hp
    change formulaRank q + 20 + 8*(n+1) ≤ k at hq
    obtain ⟨b,br,bh⟩ := body
    have u : Deduction (quantified p :: guardedScope Γ n)
        (q.existsFreeTop Kind.raw) k (d+24) :=
      price (p:=p) (q:=q) (by omega) (by omega) (by omega) b br bh rfl
    have s := one (p:=p)
    apply (ih (quantified p) (q.existsFreeTop Kind.raw) (by omega) (by omega) _ u).enlarge le_rfl
    · omega
    · rw [formulaRank_ex,show sortRank Kind.raw = 0 from rfl]; omega

theorem ranks (n : Nat) (p : Form (ScopeTransfer.slots n ++ F)) :
    formulaRank (guardedEx F n p) ≤ max 12 (formulaRank p) + 8*n ∧
    formulaRank (Telescope.witnesses F (ScopeTransfer.slots n) p) = formulaRank p := by
  induction n with
  | zero => exact ⟨(le_max_right ..).trans (Nat.le_add_right _ _),rfl⟩
  | succ n ih =>
    change Form (.raw :: (ScopeTransfer.slots n ++ F)) at p
    constructor
    · have h := (ih (quantified p)).1
      have s := one (p:=p)
      apply h.trans
      change max 12 (formulaRank (quantified p)) + 8*n ≤ max 12 (formulaRank p) + 8*(n+1)
      omega
    · apply (ih (p.existsFreeTop Kind.raw)).2.trans
      rw [formulaRank_ex, show sortRank Kind.raw = 0 from rfl, Nat.zero_max]
      rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
