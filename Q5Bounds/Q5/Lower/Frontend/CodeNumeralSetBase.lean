import Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
import Q5Bounds.Q5.Lower.Frontend.CodeRankGround

/-! # An owner for the literal names of guarded numerals -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open private Positive.renameExists Positive.renameGuard
  from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

def members (w : Raw F) : Form F :=
  ((member top (old w)).iff ((literal .here).existsFreeTop Kind.num)).forallFreeTop Kind.raw

def branch := members top :: liftHyps .raw ForcedFinish.start

theorem memberLaw : Deduction branch (members top) 0 0 := .hyp .here

theorem membersRank (w : Raw F) : formulaRank (members w) ≤ 32 := by
  simp only [members,formulaRank_all,formulaRank,member,formulaRank_ex,literal,rank_guard]
  decide

theorem renameLiteral (ρ : VariableRenaming F G) (i : Variable F Kind.raw) :
    ((literal i).existsFreeTop Kind.num).renameFree ρ =
      (literal (ρ i)).existsFreeTop Kind.num := by
  rw [Positive.renameExists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
  exact congrArg₂ Formula.conj (Positive.renameGuard (VariableRenaming.lift ρ) .here) rfl

theorem renameMembers (ρ : VariableRenaming F G) (i : Variable F Kind.raw) :
    (members (.fvar i)).renameFree ρ = members (.fvar (ρ i)) := by
  rw [members,rename_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (renameLiteral (VariableRenaming.lift ρ) .here)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
