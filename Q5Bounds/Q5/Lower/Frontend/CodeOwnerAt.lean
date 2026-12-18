import Q5Bounds.Q5.Lower.Frontend.CodeLocalLevel
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerTransfer

/-! # Transfer the guard to the chosen graph image -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

theorem guardTransferAt :
    Deduction bothVars (stage (eligible.weakenFree Kind.raw) (guard top)) 5961 116 := by
  have h : moves (guard (.fvar .here)) ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have d := transport _ h
  rw [subst_guard,subst_guard] at d
  let ρ : VariableRenaming S B := VariableRenaming.weaken Kind.raw
  rw [show Formula.weakenFree (σ := language) Kind.raw eligible =
      inst (guard (top : Raw S)) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming ρ eligible).symm,
    subst_guard]
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
