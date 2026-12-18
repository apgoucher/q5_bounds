import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryRead

/-! # Lifting a name or a refinement at the present assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem visitName (h : Laws Γ w M F H) (vy : Pf Γ (named w y) 512)
    (s : depth X ≤ 40000) (l : 32*T ≤ d)
    (go : ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
      ∀ x, Pf Θ (named (w.map g) x) 512 →
      Swap Θ (g M) (g H) x (g y) → Pf Θ (rename g X) d) : Pf Γ X (d+2^218) := by
  refine pad (readGraph (d:=d+3) (J:=H) (fun i => (h i).names) ((Laws.here h).live vy)
    s (by unfold T at l; omega) ?_) (by omega)
  intro m Δ f i x k j
  have t := (h i).named j (Foundation.carryName i vy)
  apply retain (d:=d) t (of_decide_eq_true rfl) (by rw [depth_rename]; exact s)
    (by unfold T at l; omega)
  intro Θ z v
  have useAt := comp i z
  exact go useAt x v (k.map z)

theorem visitBelow (h : Laws Γ w M F H) (op : Swap Γ M F p q)
    (vt : Pf Γ (Force.valid w t) 512) (tq : Pf Γ (edge w t q) 512)
    (s : depth X ≤ 40000) (l : 32*T ≤ d)
    (go : ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
      ∀ u, Pf Θ (Force.valid (w.map g) u) 512 →
      Pf Θ (edge (w.map g) u (g p)) 512 →
      Swap Θ (g M) (g F) u (g t) → Pf Θ (rename g X) d) : Pf Γ X (d+2^218) := by
  refine pad (readGraph (d:=d+9) (J:=F) (fun i => (h i).conditions)
    ((Laws.here h).low vt) s (by unfold T at l; omega) ?_) (by omega)
  intro m Δ f i u k j
  have sm : depth (rename f X) ≤ 40000 := by rw [depth_rename]; exact s
  have v := (h i).valid j (carryValid i vt)
  have b := (op.map i).back
  apply retain (d:=d+6) b (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Θ z back
  apply retain (d:=d+3) (carryValid z v) (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Λ a vu
  have e := comp z a
  have lift := comp i e
  have ed := (h lift).edge (carry e j) (carry a back) (carryValid lift vt) vu (carryEdge lift tq)
  apply retain (d:=d) ed (of_decide_eq_true rfl) sm (by unfold T at l; omega)
  intro Ξ z' up
  have useAt := comp lift z'
  have su := carryValid z' vu
  have paired := k.map (comp e z')
  exact go useAt u su up paired

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
