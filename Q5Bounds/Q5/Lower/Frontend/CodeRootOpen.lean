import Q5Bounds.Q5.Lower.Frontend.CodeRootPair
import Q5Bounds.Q5.Lower.Frontend.CodeTuple

/-! # Decoding a pair in the current proof context

The first and second components occupy the two new numerical slots.
All older hypotheses and the final conclusion are lifted through both. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

theorem lift_pair (B : Ctx) (x t z : Variable F Kind.num) :
    Telescope.lift (pair (number x) (number t) (number z)) B =
      pair (number (GraphKit.after B x)) (number (GraphKit.after B t))
        (number (GraphKit.after B z)) := by
  induction B with
  | nil => rfl
  | cons s B ih =>
    rw [Telescope.lift,ih]
    rfl

theorem openPair (z : Variable F Kind.num) (q : Form F) (room : 16 ≤ k)
    (rank : formulaRank q + 1 ≤ k)
    (body : Deduction
      (pair (number (.there .here)) (number .here) (number (.there (.there z))) ::
        Telescope.extend Γ [.num,.num])
      (Telescope.lift q [.num,.num]) k d) :
    Deduction Γ q (k+4) (max (Γ.length+302) d + 6) := by
  let p : Form (.num :: .num :: F) :=
    pair (number (.there .here)) (number .here) (number (.there (.there z)))
  have small : formulaRank p ≤ k := le_trans (show 2 ≤ 16 by decide) room
  have fields : Deduction Γ (Telescope.witnesses F [.num,.num] p)
      k (max (Γ.length+302) d) :=
    (pairExists (number z)).enlarge room (le_max_left ..)
  exact Telescope.consume q rank [.num,.num] p small fields
    (body.enlarge le_rfl (le_max_right ..))

end Q5Bounds.Frontend.CodeInduction.Root
