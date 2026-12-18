import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # Reading an arithmetic premise at a smaller rank

Every logical inference increases the height. A height-zero deduction
therefore reads a hypothesis, even after renaming, weakening or enlarging
the rank. This lets the arithmetic evaluator use rows unpacked by an
outer proof at any rank.
-/
namespace Q5Bounds.Frontend.SetProof
open LaverWA0

variable {n d k e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}

theorem Deriv.premise (h : Deriv Γ p k d) (z : d = 0) : p ∈ Γ := by
  induction h with
  | hyp i => exact i
  | impI | mp | classical | allI | allE => omega
  | subst _ _ ih => exact List.mem_map_of_mem (ih z)
  | weaken _ incl ih => exact incl _ (ih z)
  | enlarge _ _ ht ih => exact ih (by omega)

theorem Deriv.arithmetic (h : Deriv Γ p k 0) : AddSeed.Pf Γ p e :=
  AddSeed.get (h.premise rfl)

end Q5Bounds.Frontend.SetProof

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder

/-- The length and divisibility tests both read the same address. -/
theorem IndexRows.tree {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}
    {a l o i j p y z : Fin n} (b : IndexRows Γ a l o i j p y z)
    (ra : Register t ρ k a) : Tree Γ t.slots ρ t.reg (index k) z 3 :=
  .node (x:=o) (y:=y) b.nz.arithmetic b.last.arithmetic
    (.lit b.no.arithmetic (by decide) b.eo.arithmetic)
    (.node (x:=a) (y:=p) b.nt.arithmetic b.middle.arithmetic
      (.reg ra b.na.arithmetic)
      (.node (x:=i) (y:=j) b.np.arithmetic b.first.arithmetic
        (.lit b.ni.arithmetic (by decide) b.ei.arithmetic)
        (.lit b.nj.arithmetic (by decide) b.ej.arithmetic)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
