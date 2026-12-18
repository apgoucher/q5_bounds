import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalCases
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalSucc

/-! # Applying the numeral law in the two arithmetic cases -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Source (Deduction)

namespace Natural

theorem membershipStep (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384) :
    Deduction inductionScope belongs 65536 65536 :=
  fromNumerals (emptyNumeral (.there inductionLaw) (of_decide_eq_true rfl))
    (successorNumeral .here previousLaw (of_decide_eq_true rfl)) t

end Natural

theorem viaTransfer
    (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384)
    (bad : Deduction branch certificate (2^254) (2^254-4)) :
    Deduction start (Line.read Line.acceptable v) (2^254) (2^254+30) :=
  viaCertificate (Natural.membershipStep t) bad

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
