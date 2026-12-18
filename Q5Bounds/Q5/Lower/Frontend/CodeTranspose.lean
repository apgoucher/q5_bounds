import Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase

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

namespace Switch

theorem outSmall (S τ i : Fin n) : depth (ex (swap S.succ τ.succ i.succ 0)) ≤ 430 := by
  rw [depth_ex,swapDepth]
  decide

theorem split {r : Nat} (a : Pf Γ (swap S τ i j) d) (s : depth X ≤ 430)
    (l : Pf (incident S τ i j :: Γ) X e) (u : Pf (Switch.fixed S τ i j :: Γ) X r) :
    Pf Γ X (max d (max e r)+20) :=
  casesOr (A:=incident S τ i j) (B:=Switch.fixed S τ i j) (Hit.mk a (swapSmall S τ i j)) s l u

theorem reverseFixed (E : Order.EqEnv Γ) (a : Pf Γ (Switch.fixed S τ i j) 0) :
    Pf Γ (Switch.fixed S τ j i) 2048 := by
  let P : HF.Formula 4 := fixed 0 1 2 3
  have u := a.left (Order.fits (fixSmall S τ i j))
  let σ : Fin 4 → Fin n := Fin.cases S (three τ i j)
  let ρ : Fin 4 → Fin n := Fin.cases S (three τ j i)
  have b : ∀ l, Pf Γ (.eq (σ l) (ρ l)) 29 :=
    Fin.cases (pad (E.refl S) (by decide)) (Fin.cases (pad (E.refl τ) (by decide))
      (Fin.cases (pad u (by decide)) (Fin.cases (E.symm u) fun l => l.elim0)))
  have z : depth P = 39 := fixedDepth (0 : Fin 4) 1 2 3
  have v := E.substitute P (z.le.trans (by decide)) σ ρ b
  rw [z] at v
  exact pad (ap v a) (of_decide_eq_true rfl)

theorem existsOn (a : Pf Γ (moved S τ i) 0) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) 76 := by
  let B := incident S.succ τ.succ i.succ 0
  have v : Pf (B :: Γ.map (rename Fin.succ)) (swap S.succ τ.succ i.succ 0) 16 :=
    left (A:=B) (B:=Switch.fixed S.succ τ.succ i.succ 0) (get (d:=0) List.mem_cons_self)
      (swapSmall S.succ τ.succ i.succ 0)
  exact a.exE (v.exFresh (Order.fits (outSmall S τ i))) (Order.room (movSmall S τ i))
    (Order.room (outSmall S τ i))

theorem identity (E : Order.EqEnv Γ) (a : Pf Γ (N (moved S τ i)) d) :
    Pf Γ (swap S τ i i) (max 2 d+26) :=
  right (A:=incident S τ i i) (B:=Switch.fixed S τ i i)
    ((E.refl i).andI a (Order.fits (fixSmall S τ i i))) (swapSmall S τ i i)

theorem existsOff (E : Order.EqEnv Γ) (a : Pf Γ (N (moved S τ i)) 0) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) 40 :=
  Deriv.exI (p:=swap S.succ τ.succ i.succ 0) i (identity E a) (Order.fits (outSmall S τ i))

theorem collision (a : Pf Γ (incident S τ i j) 0) (b : Pf Γ (Switch.fixed S τ i k) 0) :
    Pf Γ .bot 25 :=
  ap (b.right (Order.fits (fixSmall S τ i k))) (some a)

end Switch

open Switch (moved swapSmall fixSmall outSmall)

theorem Swaps.reverse (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (swap S τ j i) (2^200) := by
  have l : Pf (incident S τ i j :: Γ) (swap S τ j i) 52 :=
    Switch.left (A:=incident S τ j i) (B:=Switch.fixed S τ j i)
      (Switch.reverseIncident (get List.mem_cons_self)) (swapSmall S τ j i)
  have r : Pf (Switch.fixed S τ i j :: Γ) (swap S τ j i) 2050 :=
    Switch.right (A:=incident S τ j i) (B:=Switch.fixed S τ j i)
      (Switch.reverseFixed (s.eq.push _) (get List.mem_cons_self)) (swapSmall S τ j i)
  exact pad (Switch.split a (swapSmall S τ j i) l r) (by decide)

theorem Swaps.total (s : Swaps Γ S) (τ i : Fin n) :
    Pf Γ (ex (swap S.succ τ.succ i.succ 0)) (2^200) := by
  let A := moved S τ i
  have l : Pf (A :: Γ) (ex (swap S.succ τ.succ i.succ 0)) 76 :=
    Switch.existsOn (get List.mem_cons_self)
  have r : Pf (N A :: Γ) (ex (swap S.succ τ.succ i.succ 0)) 40 :=
    Switch.existsOff (s.eq.push _) (get List.mem_cons_self)
  have u : depth (orF A (N A)) ≤ 430 := by
    simp only [A,Switch.orDepth,depth,Switch.movedDepth]
    decide
  have a : Pf Γ (orF A (N A)) 2 :=
    (get (d:=0) (Γ:=N A :: Γ) List.mem_cons_self).impI.enlarge (max_le le_rfl (Order.fits u)) le_rfl
  exact pad (casesOr (A:=A) (B:=N A) (Hit.mk a u) (outSmall S τ i) l r) (by decide)

theorem Swaps.bound (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (orF (.eq i j) (.mem j τ)) (2^200) := by
  have l : Pf (incident S τ i j :: Γ) (.mem j τ) (2^199) :=
    s.below (Force.addContext Γ (incident S τ i j)) (i:=i) (get List.mem_cons_self)
  have r : Pf (Switch.fixed S τ i j :: Γ) (.eq i j) 24 :=
    (get (d:=0) (u:=Switch.fixed S τ i j) List.mem_cons_self).left (Order.fits (fixSmall S τ i j))
  exact pad (Switch.split a (of_decide_eq_true rfl)
    (Switch.right l (of_decide_eq_true rfl)) (Switch.left r (of_decide_eq_true rfl))) (by decide)

private theorem extraIncident (s : Swaps Γ S) (a : Pf Γ (incident S τ i j) 0)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) (2^199+20) := by
  have u := Force.addContext Γ (incident S τ i k)
  have h : Pf (incident S τ i k :: Γ) (.eq j k) (2^199) :=
    s.single u (extra _ a) (get List.mem_cons_self)
  have p : Pf (Switch.fixed S τ i k :: Γ) .bot 25 :=
    Switch.collision (extra _ a) (get (u:=Switch.fixed S τ i k) List.mem_cons_self)
  exact Switch.split b (of_decide_eq_true rfl)
    h (Switch.fromFalse p (of_decide_eq_true rfl))

private theorem extraFixed (E : Order.EqEnv Γ) (a : Pf Γ (Switch.fixed S τ i j) 0)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) 532 := by
  have p : Pf (incident S τ i k :: Γ) .bot 25 :=
    Switch.collision (get (u:=incident S τ i k) List.mem_cons_self) (extra _ a)
  have q : Pf (Switch.fixed S τ i k :: Γ) (Switch.fixed S τ i k) 0 := get List.mem_cons_self
  have h := (E.push (Switch.fixed S τ i k)).trans (extra _ (E.symm (a.left (Order.fits (fixSmall S τ i j)))))
    (q.left (Order.fits (fixSmall S τ i k)))
  exact Switch.split b (of_decide_eq_true rfl)
    (Switch.fromFalse p (of_decide_eq_true rfl)) h

theorem Swaps.unique (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512)
    (b : Pf Γ (swap S τ i k) 512) : Pf Γ (.eq j k) (2^200) := by
  have h := Force.addContext Γ (incident S τ i j)
  have l := extraIncident (s.map h)
    (get (u:=incident S τ i j) List.mem_cons_self) (extra _ b)
  have r := extraFixed (s.eq.push (Switch.fixed S τ i j))
    (get (u:=Switch.fixed S τ i j) List.mem_cons_self) (extra _ b)
  exact pad (Switch.split a (of_decide_eq_true rfl) l r) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
