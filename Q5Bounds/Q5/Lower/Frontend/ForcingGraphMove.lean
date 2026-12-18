import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAlong
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphBatch

/-! # Formula movement at an arbitrary tuple of quotient edges

The batch invariant retains a literal representative for every edge
already opened. One earlier edge is opened at each induction step.
At zero all the representatives inhabit a single scope. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open GraphKit (Clause standard ambientTest)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open Source.Forcing.Realize (tests)
private theorem moveBatch (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests)
    (x y : Fin n → Idx F) (k : Nat) (sk : k ≤ n)
    (w : Moves Γ (ι .here) a d) (hd : d + 4*k ≤ 64)
    (s : TestScope Γ ι (112+d)) (rows : Batch Γ ι a x y k d) :
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) (53000+8*k) ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) (53000+8*k) := by
  induction k generalizing F d with
  | zero =>
    have p := along P arity (size.trans (by decide)) hc w (by omega) s x y
      (fun i => (rows.left i).enlarge le_rfl (by omega))
      (fun i => (rows.right i).enlarge le_rfl (by omega)) (by
        intro i
        obtain ⟨u,v,r⟩ := rows.seen i (Nat.zero_le _)
        exact ⟨u,v,r.enlarge le_rfl (by omega)⟩)
    exact ⟨p.1.enlarge le_rfl (by decide),p.2.enlarge le_rfl (by decide)⟩
  | succ k ih =>
    let i : Fin n := ⟨k,sk⟩
    have j := rows.waiting i (Nat.lt_succ_self k)
    have z := ((s.lift .raw).weaken (sourceBody (ι .here) a (x i) (y i))).lift .raw
    have t := z.weaken (rowBody (ι .here) a (x i) (y i))
    have child := ih (ι:=fun v => twice (ι v)) (twice ∘ x) (twice ∘ y)
      (by omega) (w.inRow (x i) (y i)) (by omega) t (rows.advance i rfl)
    have cost : max (52000+d) (53000+8*k)+8 ≤ 53000+8*(k+1) := by omega
    exact ⟨(useTupleRow (σ:=x) (τ:=y) (size.trans (by decide)) j child.1).enlarge le_rfl cost,
      (useTupleRow (σ:=y) (τ:=x) (size.trans (by decide)) j child.2).enlarge le_rfl cost⟩

theorem movement (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests) : Assemble.MoveBody P := by
  intro F Γ ι a b d w hd s p x y hx hy he
  have rows : Batch Γ ι a x y n d :=
    ⟨fun i => (hx i).enlarge le_rfl (by omega),fun i => (hy i).enlarge le_rfl (by omega),
     fun i _ => (openJ p (hx i) (hy i) (he i)).enlarge le_rfl (by omega),
     fun i lt => False.elim (Nat.not_le_of_gt i.isLt lt)⟩
  have ans := moveBatch P arity size hc x y n le_rfl w (by omega) s rows
  exact ⟨ans.1.enlarge le_rfl (by omega),ans.2.enlarge le_rfl (by omega)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
