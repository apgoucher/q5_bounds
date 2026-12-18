import Q5Bounds.Q5.Lower.Frontend.CodeForceClose

/-! # Introducing a forced implication at an arbitrary condition

Open a fresh, stronger condition. Its carrier, order and set of names
are inherited from the original condition, as is the tuple of names.
The order entry still refers to the original condition in its last slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open private read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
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
open private shifted Q5Bounds.Frontend.CodeInduction.Line.Ground.body
  from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {F : Ctx} {Γ : Assumptions F} {r k d : Nat}

abbrev old (v : Raw F) := v.weakenFree Kind.raw

def down (η : Fin (r+4) → Raw F) : Fin (r+4) → Raw (.raw :: F) :=
  Fin.cases top (fun j => old (η j.succ))

def assumeAt (Γ : Assumptions F) (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :=
  atNames φ (down η) ::
    read (entry 0 1 2) (three (old (η 2)) top (old (η 0))) ::
    read (.mem 0 1) (two top (old (η 1))) :: guard top :: liftHyps .raw Γ

private theorem readAll {n : Nat} (p : HF.Formula (n+1)) (η : Fin n → Raw F) :
    read (.all p) η =
      ((guard top).imp (read p (Fin.cases top (old ∘ η)))).forallFreeTop Kind.raw := by
  rw [read_ambient,read_ambient]
  rfl

private theorem shiftedDown (φ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    read (shifted φ) (Fin.cases top (old ∘ η)) = atNames φ (down η) := by
  let f : Fin (r+4) → Fin (r+5) := Fin.cases 0 (fun j => j.succ.succ)
  have e : down η = Fin.cases top (old ∘ η) ∘ f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e,atNames,← read_rename,Restricted.test,renameTranslate]
  rfl

/-- The implication in the ground test uses both the new condition
and the old one for the order entry. Only the new one enters the tests. -/
theorem impShape (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F) :
    atNames (.imp φ ψ) η =
      ((guard top).imp
        ((read (.mem 0 1) (two top (old (η 1)))).imp
          ((read (entry 0 1 2) (three (old (η 2)) top (old (η 0)))).imp
            ((atNames φ (down η)).imp (atNames ψ (down η)))))).forallFreeTop Kind.raw := by
  have mem : HF.Formula.mem 0 (1 : Fin (r+4)).succ =
      rename (two 0 (1 : Fin (r+4)).succ) (.mem 0 1) := rfl
  have order : entry (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ =
      rename (three (2 : Fin (r+4)).succ 0 (0 : Fin (r+4)).succ) (entry 0 1 2) := rfl
  change read (.all (Q5Bounds.Frontend.CodeInduction.Line.Ground.body φ ψ)) η = _
  rw [readAll,Q5Bounds.Frontend.CodeInduction.Line.Ground.body,
    read_imp,read_imp,read_imp,shiftedDown,shiftedDown,mem,order,
    read_rename,read_rename,two_map,three_map]
  rfl

private theorem discharge {p q u v w : Form (.raw :: F)}
    (rank : formulaRank ((p.imp (q.imp (u.imp (v.imp w)))).forallFreeTop Kind.raw) ≤ k)
    (h : Deduction (v :: u :: q :: p :: liftHyps .raw Γ) w k d) :
    Deduction Γ ((p.imp (q.imp (u.imp (v.imp w)))).forallFreeTop Kind.raw) k (d+5) := by
  apply h.intro.intro.intro.intro.allI.enlarge _ le_rfl
  rw [Proof.formulaRank_all] at rank
  have tail {a b : Form (.raw :: F)} (s : formulaRank (a.imp b) ≤ k) :
      formulaRank b ≤ k := by rw [formulaRank] at s; omega
  have h₁ := (Nat.le_add_right _ 2).trans rank
  have h₂ := tail h₁
  have h₃ := tail h₂
  have h₄ := tail h₃
  exact max_le (max_le (max_le (max_le (max_le le_rfl h₄) h₃) h₂) h₁) rank

theorem impIntroAt (φ ψ : HF.Formula r) (η : Fin (r+4) → Raw F)
    (room : 362 + 16 * GraphKit.depth (.imp φ ψ) ≤ k)
    (body : Deduction (assumeAt Γ φ η) (atNames ψ (down η)) k d) :
    Deduction Γ (atNames (.imp φ ψ) η) k (d+5) := by
  have rank : formulaRank (atNames (.imp φ ψ) η) ≤ k := (forceRank _ _).trans room
  rw [impShape] at rank ⊢
  exact discharge rank body

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
