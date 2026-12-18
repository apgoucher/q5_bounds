import Q5Bounds.Q5.Lower.Frontend.CodeSetReplay
import Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
import Q5Bounds.Q5.Lower.Frontend.CodeLinkApply
import Q5Bounds.Q5.Lower.Frontend.CodeLinkKeep
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural

/-! # Specialising a set-language deduction to the verifier input

The input guard is already held in the setup context. The list of facts
is precisely the list used by the set proof, interpreted at the input.
After the cut, the eleven guards are kept together with the packet.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n m k d h : Nat} {F : Ctx} {Γ : Assumptions F}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction CodeInduction.ForcedFinish

/-- Transport the setup implication and discharge the arithmetic premise.
The forcing construction is a proof argument, never a semantic axiom. -/
theorem Deriv.atInput {Ω : List (HF.Formula 1)} {r : Nat}
    (a : Deriv Ω Link.construction r d)
    (room : r ≤ 2^256) (bound : h+d ≤ 2^256-254)
    (facts : ∀ u ∈ Ω, Deduction start (read u Link.input) (2^256) h)
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384)
    (reject : Deduction Link.Accept.branch Link.Accept.certificate (2^254) (2^254-4)) :
    Deduction start (request Line.acceptable (laws (attached Link.kept))) (2^256) (2^256) := by
  have s : Supply start Link.input Ω (2^256) h :=
    ⟨fun _ => (Deduction.hyp Link.Accept.valid).enlarge (Nat.zero_le _) (Nat.zero_le _), facts⟩
  exact Link.keepGoal (Link.applyConstruction ((a.transport room s).enlarge le_rfl bound)
    (Link.Accept.Natural.membershipStep transfer) reject)

end Q5Bounds.Frontend.SetProof
