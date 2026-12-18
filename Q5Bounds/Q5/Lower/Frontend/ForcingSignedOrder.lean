import Q5Bounds.Q5.Lower.Frontend.ForcingJointCut

/-! # Reading and writing an order from its two descriptions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Order.putBody from Q5Bounds.Q5.Lower.Frontend.CodeSetOrder

theorem writeAt {D s p q : Fin n} (edge : Pf Γ (Order.describes edgeF D s) 0)
    (h : pairLaw n ∈ Γ) (pq : Pf Γ (relationF s p q) d)
    (qq : Pf Γ (relationF s q q) d) : Pf Γ (entry D p q) (max d 512 + 256) := by
  let uv := VonNeumannArithmetic.ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have e := Force.carry (added uv Γ) edge
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at e
  have e' : Pf Δ (Order.describes edgeF D.succ s.succ) 128 := pad e (by decide)
  have law := (Order.spec e' 0 dep_edge).2
  rw [renameEdge] at law
  have ev := ap law (Order.putBody ord pp vv)
  have w := ord.andI ev (of_decide_eq_true rfl)
  have z := w.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs h p q).exE (q:=entry D p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem diagonalAt {C s p : Fin n} (desc : Pf Γ (Order.describes carrierF C s) 0)
    (v : Pf Γ (.mem p C) 0) : Pf Γ (relationF s p p) 155 := by
  have r : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have e := (Order.spec (pad desc (by decide)) p r).1
  rw [renameCarrier] at e
  exact ap e v

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
