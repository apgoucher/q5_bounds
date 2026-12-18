import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph

/-! # The checked ordinal lies inside the fifth power

Transitivity gives the first inclusion. Applying monotonicity of
the power operation four times gives the other four. The deduction
runs in one bundle on the six names supplied by the head. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T tr named get carry comp)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z k J u v a b : Fin n} {t : Fin 6 → Fin n}
attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (both subset)
open Q5Bounds.Theory (transitiveFormula)
open Measure (Pr take pad ap specialize)
open private Checked.Card.above from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves

namespace Nested
private def pw (u v : Fin n) := HF.Formula.all (both (.mem 0 v.succ) (subset 0 u.succ))

private theorem trans (l : Pr Γ (subset x u) d) (r : Pr Γ (subset u v) e) :
    Pr Γ (subset x v) (max d e + 12) := by
  let P := HF.Formula.mem 0 x.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have t : Pr Ξ P 0 := take List.mem_cons_self
  have u₀ : Pr Ξ (subset x.succ u.succ) d := Order.AtRank.extra P (l.subst Fin.succ)
  have v₀ : Pr Ξ (subset u.succ v.succ) e := Order.AtRank.extra P (r.subst Fin.succ)
  have h := ap (specialize v₀ 0 (of_decide_eq_true rfl))
    (ap (specialize u₀ 0 (of_decide_eq_true rfl)) t)
  exact h.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem first (t : Pr Γ (transitiveFormula u) 0) (p : Pr Γ (pw u v) 0) :
    Pr Γ (subset u v) 40 := by
  let P := HF.Formula.mem 0 u.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have h : Pr Ξ P 0 := take List.mem_cons_self
  have tr' : Pr Ξ (transitiveFormula u.succ) 0 := Order.AtRank.extra P (t.subst Fin.succ)
  have x : Pr Ξ (subset 0 u.succ) 3 := ap (specialize tr' 0 (of_decide_eq_true rfl)) h
  have c : Pr Ξ (pw u.succ v.succ) 0 := Order.AtRank.extra P (p.subst Fin.succ)
  have i : Pr Ξ (both (.mem 0 v.succ) (subset 0 u.succ)) 2 :=
    specialize c 0 (of_decide_eq_true rfl)
  exact (ap (i.right (of_decide_eq_true rfl)) x).impI.allI.enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem step (p : Pr Γ (pw x u) 0) (q : Pr Γ (pw u v) 0)
    (sm : Pr Γ (subset x u) d) : Pr Γ (subset u v) (d+48) := by
  let P := HF.Formula.mem 0 u.succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have px : Pr Ξ (pw x.succ u.succ) 0 := Order.AtRank.extra P (p.subst Fin.succ)
  have pu : Pr Ξ (pw u.succ v.succ) 0 := Order.AtRank.extra P (q.subst Fin.succ)
  have down : Pr Ξ (both (.mem 0 u.succ) (subset 0 x.succ)) 2 :=
    specialize px 0 (of_decide_eq_true rfl)
  have into : Pr Ξ (both (.mem 0 v.succ) (subset 0 u.succ)) 2 :=
    specialize pu 0 (of_decide_eq_true rfl)
  have b : Pr Ξ (subset x.succ u.succ) d := Order.AtRank.extra P (sm.subst Fin.succ)
  have a : Pr Ξ (subset 0 x.succ) 27 :=
    ap (down.left (of_decide_eq_true rfl)) (take (d:=0) List.mem_cons_self)
  exact (ap (into.right (of_decide_eq_true rfl)) (trans a b)).impI.allI.enlarge
    (of_decide_eq_true rfl) (by omega)

def chain : List (HF.Formula 6) :=
  [transitiveFormula 0, pw 0 1, pw 1 2, pw 2 3, pw 3 4, pw 4 5]

theorem prove : Pr chain (rename (two 0 5) (subset 0 1)) 320 := by
  have p0 : Pr chain (pw 0 1) 0 := take (.tail _ List.mem_cons_self)
  have p1 : Pr chain (pw 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have p2 : Pr chain (pw 2 3) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p3 : Pr chain (pw 3 4) 0 := take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p4 : Pr chain (pw 4 5) 0 := take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have a := first (take List.mem_cons_self) p0
  have b := step p0 p1 a
  have c := step p1 p2 b
  have d := step p2 p3 c
  have e := step p3 p4 d
  exact pad (trans (trans (trans (trans a b) c) d) e) (by decide)

theorem small : ∀ q ∈ chain, depth q ≤ 2^220 := by
  simp only [chain,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

end Nested

theorem Head.firstSubsetLast (h : Head ps Γ α W M L H t B k) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 0) (t 5)) (subset 0 1)) (52*T) := by
  have tl : Pf Γ (tr (targetSite α) (α 13) t (transitiveFormula 0)) (51*T+2000) := by
    let P := HF.Formula.mem (α 8) (α 9)
    have i := Force.addContext Γ P
    have o := Order.Compose.ordOfReg h.high.data.low.reg
    have l := Order.Compose.ordinalDown (Order.extra P o)
      (t:=α 8) (get (d:=0) List.mem_cons_self)
    have a := Checked.Card.transitiveAt (p:=α 13) t 0 (comp h.origin i) (h.un.map i)
      (Force.pad (Order.extra P h.right.live) (by decide))
      (Force.pad (Order.extra P h.cl) (by decide)) (Force.pad l (by decide))
    exact Force.pad (a.inlineProof (Checked.Card.above h.origin h.un)) (by decide)
  have power (i : Fin 5) :
      Pf Γ (tr (targetSite α) (α 13) t (Nested.pw i.castSucc i.succ)) (51*T+2000) := by
    rw [show Nested.pw i.castSucc i.succ = rename (three i.succ i.castSucc 0) Power.claim from rfl,
      Force.trRename,SetArithmetic.three_map]
    exact Force.pad (h.chain.powerAt h.origin i (t 0)) (by decide)
  have b : Force.Bundle.Ready Γ (targetSite α) (α 13) t Nested.chain (51*T+2000) := by
    refine ⟨⟨fun q hq => ?_⟩, validAt h.origin,fun j => Force.pad (h.chain.inside j).live (by decide)⟩
    simp only [Nested.chain,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tl
    · exact power 0
    · exact power 1
    · exact power 2
    · exact power 3
    · exact power 4
  have a := b.force Nested.prove le_rfl Nested.small (Listing.basis h.origin).order (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at a
  exact Force.pad a (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
