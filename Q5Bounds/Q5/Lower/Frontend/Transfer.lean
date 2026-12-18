import Q5Bounds.Q5.Lower.GraphEntry

/-! # Pairing source and target assignments for graph slots -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphEntry (slots atSlot)

variable {U F : Ctx}

private def paired : {U : Ctx} → Actual U F → Actual U F → Actual (slots U) F
  | [], _, _ => VariableSubstitution.empty
  | _ :: _, ρ, η =>
    VariableSubstitution.cons (ρ .here) (VariableSubstitution.cons (η .here)
      (paired (fun i => ρ (.there i)) (fun i => η (.there i))))

private theorem paired_at (ρ η : Actual U F) {s : Kind} (i : Variable U s) (b : Bool) :
    paired ρ η (atSlot b i) = if b then η i else ρ i := by
  induction i with
  | here => cases b <;> rfl
  | there i ih => exact ih (fun j => ρ (.there j)) (fun j => η (.there j))

end Q5Bounds.Frontend
