import Q5Bounds.Q5.Lower.GraphEntry
import Q5Bounds.Q5.Lower.GraphTransfer

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open ScopeTransfer (slots)
variable {n : Nat}

private theorem onlyRaw {i : Kind} (v : Variable (slots n) i) : i = .raw := by
  induction n with
  | zero => cases v
  | succ n ih =>
    cases v with
    | here => rfl
    | there v => exact ih v

/-- Logical depth before relativisation. -/
def depth : {n : Nat} → HF.Formula n → Nat
  | _, .bot | _, .eq .. | _, .mem .. => 0
  | _, .imp P Q => max (depth P) (depth Q) + 1
  | _, .all P => depth P + 1

private theorem lengths (n : Nat) :
    (indices (slots n)).length = n ∧ (GraphEntry.slots (slots n)).length = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [slots,indices,List.length_cons,List.length_map,GraphEntry.slots]
    omega

end Q5Bounds.Q5.Lower.GraphKit
