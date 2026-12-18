import Q5Bounds.Q5.Lower.Frontend.CodeTranspose

/-! # Passing from oriented entries to the partial matching -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open Switch (fromFalse)

structure Edges (Γ : List (HF.Formula n)) (S : Fin n) : Prop where
  forward : ∀ {τ i j k}, Pf Γ (tripleF S τ i j) 0 → Pf Γ (tripleF S τ i k) 0 →
    Pf Γ (.eq j k) (2^198)
  backward : ∀ {τ i j k}, Pf Γ (tripleF S τ j i) 0 → Pf Γ (tripleF S τ k i) 0 →
    Pf Γ (.eq j k) (2^198)
  apart : ∀ {τ i j k}, Pf Γ (tripleF S τ j i) 0 → Pf Γ (tripleF S τ i k) 0 →
    Pf Γ .bot (2^198)
  typed : ∀ {τ i j}, Pf Γ (tripleF S τ i j) 0 →
    Pf Γ (.mem i τ) (2^198) ∧ Pf Γ (.mem j τ) (2^198)

def Oriented (Γ : List (HF.Formula n)) (S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → Edges Δ (f S)

theorem Oriented.map (a : Oriented Γ S) (h : Force.extend f Γ Δ) :
    Oriented Δ (f S) := fun r => a (comp h r)

theorem Oriented.push (a : Oriented Γ S) (X : HF.Formula n) :
    Oriented (X :: Γ) S := Oriented.map a (Force.addContext Γ X)

theorem Switch.casesIncident {r : Nat} (a : Pf Γ (incident S τ i j) d)
    (s : depth X ≤ 430) (l : Pf (tripleF S τ i j :: Γ) X e)
    (u : Pf (tripleF S τ j i :: Γ) X r) :
    Pf Γ X (max d (max e r)+20) :=
  casesOr (A:=tripleF S τ i j) (B:=tripleF S τ j i)
    (Hit.mk a (incSmall S τ i j)) s l u

private theorem direct (a : Oriented Γ S)
    (x : Pf Γ (tripleF S τ i j) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^198+30) := by
  have u := a (Force.addContext Γ (tripleF S τ i k))
  have v := a (Force.addContext Γ (tripleF S τ k i))
  have l := u.forward (extra _ x) (get (u:=tripleF S τ i k) List.mem_cons_self)
  have r := v.apart (get (u:=tripleF S τ k i) List.mem_cons_self) (extra _ x)
  exact Switch.casesIncident y (of_decide_eq_true rfl) l
    (fromFalse r (of_decide_eq_true rfl))

private theorem inverse (a : Oriented Γ S)
    (x : Pf Γ (tripleF S τ j i) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^198+30) := by
  have u := a (Force.addContext Γ (tripleF S τ i k))
  have v := a (Force.addContext Γ (tripleF S τ k i))
  have l := u.apart (extra _ x) (get (u:=tripleF S τ i k) List.mem_cons_self)
  have r := v.backward (extra _ x) (get (u:=tripleF S τ k i) List.mem_cons_self)
  exact Switch.casesIncident y (of_decide_eq_true rfl)
    (fromFalse l (of_decide_eq_true rfl)) r

theorem Oriented.single (a : Oriented Γ S)
    (x : Pf Γ (incident S τ i j) 0) (y : Pf Γ (incident S τ i k) 0) :
    Pf Γ (.eq j k) (2^199) :=
  pad (Switch.casesIncident x (of_decide_eq_true rfl)
    (direct (Oriented.push a _) (get List.mem_cons_self) (extra _ y))
    (inverse (Oriented.push a _) (get List.mem_cons_self) (extra _ y))) (by decide)

theorem Oriented.typed (a : Oriented Γ S)
    (x : Pf Γ (incident S τ i j) 0) : Pf Γ (.mem j τ) (2^199) := by
  have u := a (Force.addContext Γ (tripleF S τ i j))
  have v := a (Force.addContext Γ (tripleF S τ j i))
  exact pad (Switch.casesIncident x (of_decide_eq_true rfl)
    (u.typed (get (u:=tripleF S τ i j) List.mem_cons_self)).2
    (v.typed (get (u:=tripleF S τ j i) List.mem_cons_self)).1) (by decide)

theorem Oriented.swaps (a : Oriented Γ S) (E : Order.EqEnv Γ) : Swaps Γ S :=
  ⟨E,fun h => Oriented.single (Oriented.map a h),fun h => Oriented.typed (Oriented.map a h)⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
