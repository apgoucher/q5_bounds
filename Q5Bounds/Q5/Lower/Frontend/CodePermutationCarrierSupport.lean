import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierTypes

/-! # Local support tests for the action on conditions

The first raw clause follows from the graph, the index table, and rank
transport along the recursive edge. For each of the remaining clauses
the original bound is supplied before asking for the new one.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open GraphKit.Orders (regularF)
open Order.Compose (indices ranks)
variable {p q : Fin n}

structure Bounds (Γ : List (HF.Formula n)) (F : Fin n) : Prop where
  ranksAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (regularF t) 0 →
      Hit Δ (ranks q t) 123 → Goal Δ (ranks p t) (29*Force.T)
  indicesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (coordinateF t) 0 →
      Hit Δ (indices q t) 123 → Goal Δ (indices p t) (29*Force.T)

theorem rawAt (k : KeepsLevel Γ F) (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (b : Bounds Γ F) (i : Force.extend f Γ Δ) (q p : Fin m)
    (e : Pf Δ (entry (f F) q p) 0) (src : Pf Δ (raw q) 72) : Pf Δ (raw p) (30*Force.T) := by
  have a := allTypes (k.map i) (s.map i) (carryGraph i g) e src
  have u := Hit.mk src ((depthRaw q).trans (by decide))
  have v := u.fields
  have l := Order.added (regularF 0) Δ
  have r := Order.added (coordinateF 0) Δ
  have h := b.ranksAt (comp i l) q.succ p.succ 0 (carry l e) (u.shiftRaw l).pf
    (get List.mem_cons_self) v.right.left.fresh.start
  have t := b.indicesAt (comp i r) q.succ p.succ 0 (carry r e) (u.shiftRaw r).pf
    (get List.mem_cons_self) v.right.right.fresh.start
  have j := a.leftRight (h.imp.all.leftRight t.imp.all)
  have sm := (depthRaw p).trans (show 300 ≤ 430 by decide)
  rw [Order.Compose.rawEq] at sm ⊢
  exact pad (j sm) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
