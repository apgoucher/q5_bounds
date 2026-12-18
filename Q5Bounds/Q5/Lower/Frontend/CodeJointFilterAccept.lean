import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLive
import Q5Bounds.Q5.Lower.Frontend.CodeJointSelect

/-! # Retention using a weaker tag

It suffices to find a small row labelled by a condition above the current
one, provided activity and the predicate hold at that label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide Q5Bounds.Choice.SetForcing
variable {q : Fin n}

def Low (Γ : List (HF.Formula n)) (w : Site n) (L A : Fin n) (ρ : Fin 4 → Fin n)
    (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 →
      Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T) →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r z j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) (g q) r) (2^239) →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))) 512 →
          Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T) →
          Pf Ξ (doubleton r r z) 0 → Pf Ξ (VonNeumannArithmetic.ordered (g t) z j) 0 →
          Pf Ξ (.mem j (g (f L))) (2^220) → Pf Ξ (rename g X) (39*T)) →
        Pf Δ X (42*T)

theorem Low.map {f : Fin n → Fin m} (l : Low Γ w L A ρ P) (i : Force.extend f Γ Δ) :
    Low Δ (w.map f) (f L) (f A) (f ∘ ρ) P := fun k => l (comp i k)

private theorem introduce (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w r) 512)
    (a : Pf Γ (Atoms.EqLogic.active w r t A) 512)
    (u : Pf Γ (Select.At w r t ρ P) (38*T)) (c : Pf Γ (doubleton r r z) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 0) :
    Pf Γ (test P w A ρ j) (38*T+132) := by
  have l := rowDepth P w A ρ j t z r
  simp only [row,depth_and] at l
  have k := a.andI (show Pf Γ (tr w r (Fin.cases t ρ) P) (38*T) from u)
    (roomForRow (by rw [depth_and]; omega))
  have b := v.andI k (roomForRow (by simp only [depth_and]; omega))
  have h := c.andI b (roomForRow (by simp only [depth_and]; omega))
  have g := o.andI h (roomForRow (by simp only [depth_and]; omega))
  apply Deriv.exI t _ (roomForRow ((testDepth P w A ρ j).trans (by omega)))
  rw [Line.rename_ex,Line.rename_ex,renRow]
  apply Deriv.exI z _ (roomForRow (by
    rw [depth_ex,depth_ex]; exact Nat.le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (rowDepth ..) 3) 3) (by omega)))
  rw [Line.rename_ex,renRow]
  apply Deriv.exI r _ (roomForRow (by
    rw [depth_ex]; exact Nat.le_trans (Nat.add_le_add_right (rowDepth ..) 3) (by omega)))
  rw [renRow]
  exact pad g (by unfold T; omega)

def condition (w : Site n) (q z : Fin n) :=
  ex (andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ)))

def mark (w : Site n) (q z : Fin n) := orF (empty z) (condition w q z)

/-- Price the activation by the actual cost of the entry proof. The same
row rule serves a large separation test and a direct union of names. -/
theorem activateAt (v : Pf Γ (Force.valid w q) 512) (u : Pf Γ (Force.valid w r) 512)
    (l : Pf Γ (edge w q r) (2^239)) (c : Pf Γ (doubleton r r z) 0)
    (e : Pf Γ (entry h t z) d) (room : 2^240+2 ≤ d) :
    Pf Γ (Atoms.EqLogic.active w q t h) (d+36) := by
  have b := v.andI l (of_decide_eq_true rfl)
  have g := c.andI (u.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have a : Pf Γ (condition w q z) (2^240) := by
    unfold condition
    apply pad (d:=2^239+84) _ (by decide)
    exact Deriv.exI r g (of_decide_eq_true rfl)
  have k : Pf Γ (mark w q z) (2^240+2) :=
    (Order.extra (N (empty z)) a).impI.enlarge (of_decide_eq_true rfl) (by decide)
  unfold Atoms.EqLogic.active Certificate.activeF
  apply Deriv.exI (d:=d+24) z _ (of_decide_eq_true rfl)
  have a' := e.andI (pad k room) (of_decide_eq_true rfl)
  rw [Nat.max_self] at a'
  exact a'

theorem accept {f : Fin n → Fin m} (s : depth P ≤ 9000) (b : Pf Γ (spec P w L A ρ h) 0)
    (l : Low Γ w L A ρ P) (i : Force.extend f Γ Δ) (q t : Fin m)
    (v : Pf Δ (Force.valid (w.map f) q) 512)
    (a : Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512)
    (u : Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T)) :
    Pf Δ (Atoms.EqLogic.active (w.map f) q t (f h)) (42*T) := by
  apply l i q t v a u _ ((activeDepth ..).trans (by decide))
  intro k Ξ g e r z j vr qr ac p c o m
  have y := introduce s vr ac p c o
  have d := carry (comp i e) b
  rw [renSpec] at d
  have m' := write s d m y
  have z' := activateAt (d:=38*T+300) (carryValid e v) vr qr c
    (pad (Graph.entryIntro o m') (by unfold T; omega)) (by decide)
  unfold Atoms.EqLogic.active at z' ⊢
  exact pad z' (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
