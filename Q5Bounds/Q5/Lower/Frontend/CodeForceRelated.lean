import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # Carrying two pointwise equal lists of live names through a forced binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

/-- Save both directions once. Implication will reverse them for its domain. -/
structure Related (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (h : Nat) : Prop where
  first (i : Fin r) : Pf Γ (named w (σ i)) (T+64)
  second (i : Fin r) : Pf Γ (named w (τ i)) (T+64)
  go (i : Fin r) : Pf Γ (eqAt w p (σ i) (τ i)) h
  back (i : Fin r) : Pf Γ (eqAt w p (τ i) (σ i)) h

theorem Related.flip (a : Related Γ w p σ τ h) : Related Γ w p τ σ h :=
  ⟨a.second, a.first, a.back, a.go⟩

theorem Related.map (a : Related Γ w p σ τ h) (i : extend f Γ Δ) :
    Related Δ (w.map f) (f p) (f ∘ σ) (f ∘ τ) h :=
  ⟨fun j => carry i (a.first j), fun j => carry i (a.second j),
   fun j => carryEq i (a.go j), fun j => carryEq i (a.back j)⟩

theorem Related.add (a : Related Γ w p σ τ h) (b : HF.Formula n) :
    Related (b :: Γ) w p σ τ h := a.map (addContext Γ b)

private theorem eqBelow (laws : Laws Γ w) (large : 2^249 ≤ h)
    (v : Pf Γ (valid w p) (T+64)) (u : Pf Γ (valid w q) (T+64))
    (l : Pf Γ (edge w q p) (T+64)) (a : Pf Γ (eqAt w p x y) h) :
    Pf Γ (eqAt w q x y) (h+4) := by
  have b := laws.here.down (r:=2) (.eq 0 1) p q (two x y)
  exact pad (ap (ap (ap (ap b v) u) l) a) (by unfold T; omega)

theorem Related.below (a : Related Γ w p σ τ h) (laws : Laws Γ w) (large : 2^249 ≤ h)
    (v : Pf Γ (valid w p) (T+64)) (u : Pf Γ (valid w q) (T+64))
    (l : Pf Γ (edge w q p) (T+64)) : Related Γ w q σ τ (h+4) :=
  ⟨a.first, a.second, fun j => eqBelow laws large v u l (a.go j),
    fun j => eqBelow laws large v u l (a.back j)⟩

theorem Related.fresh (a : Related Γ w p σ τ h) (eqs : Congruence Γ w)
    (large : 2^249 ≤ h) (v : Pf Γ (valid w p) (T+64)) :
    Related (binder Γ w) (w.map Fin.succ) p.succ
      (Fin.cases 0 (Fin.succ ∘ σ)) (Fin.cases 0 (Fin.succ ∘ τ)) h := by
  have i := intoBinder Γ w
  have b := a.map i
  have n := pad (topName Γ w) (Nat.le_add_right T 64)
  have e := pad ((eqs i).refl (carryValid i v) n) (by omega : 2^248 ≤ h)
  constructor
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact n
    · exact b.first i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact n
    · exact b.second i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact e
    · exact b.go i
  · intro j; refine Fin.cases ?_ (fun i => ?_) j
    · exact e
    · exact b.back i

theorem Congruence.relate (eqs : Congruence Γ w) (v : Pf Γ (valid w p) (T+64))
    (a : ∀ i, Pf Γ (named w (σ i)) (T+64)) (b : ∀ i, Pf Γ (named w (τ i)) (T+64))
    (e : ∀ i, Pf Γ (eqAt w p (σ i) (τ i)) (2^248)) :
    Related Γ w p σ τ (2^249) :=
  ⟨a, b, fun i => pad (e i) (by decide),
    fun i => pad (ap (eqs.here.symm v (a i) (b i)) (e i)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Force
end
