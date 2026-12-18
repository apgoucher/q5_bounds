import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # Writing a concrete arrow and excluding changes below the smaller level -/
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

open Order.Compose (Goal done)
open Prepared (closeBlock shiftSlots)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
namespace Table
variable {M b c q t z v : Fin n}

theorem write (h : Pf Γ (defines S M b c q t) 0)
    (a : Pf Γ (arrow b c q t τ i j) (2^198))
    (p : Pf Γ (VonNeumannArithmetic.ordered i j v) 48)
    (r : Pf Γ (VonNeumannArithmetic.ordered τ v z) 48)
    (l : Pf Γ (.mem z M) (2^198)) :
    Pf Γ (tripleF S τ i j) (2^199) := by
  let σ : Fin (n+4) → Fin n := Fin.cases v (Fin.cases j (Fin.cases i (Fin.cases τ id)))
  let R := row (up4 z) (up4 b) (up4 c) (up4 q) (up4 t) 3 2 1 0
  have u : Goal Γ (row z b c q t τ i j v) (2^198+48) :=
    (done p).leftRight ((done r).leftRight (done a))
  have k : Pf Γ (rename σ R) (2^198+48) := by
    unfold R
    rw [renRow]
    exact u ((depRow z b c q t τ i j v).trans (by decide))
  have sm := Order.fits ((depTest z b c q t).trans (by decide))
  have code := closeBlock (r:=n) (m:=4) (f:=σ) (u:=R) k sm
  rw [show σ ∘ shiftSlots n 4 = id from rfl,renameId] at code
  have ready : Pf Γ (test z b c q t) (2^198+96) := code
  have spec := (Hit.mk (atCode h z) (by
    have size := depTest z b c q t
    simp only [iffF,depth_and,depth]
    omega)).right
  have m := (spec.ap (((done l).leftRight (done ready)) spec.assume.size)).pf
  let A := HF.Formula.mem z S
  have u := Atoms.Equation.put (extra A p) (extra A r) (get (u:=A) List.mem_cons_self)
  have sz := Switch.tripleDepth S τ i j
  apply (m.cut u).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

theorem writeSwap (h : Pf Γ (defines S M b c q t) 0)
    (a : Pf Γ (arrow b c q t τ i j) (2^198))
    (p : Pf Γ (VonNeumannArithmetic.ordered i j v) 48)
    (r : Pf Γ (VonNeumannArithmetic.ordered τ v z) 48)
    (l : Pf Γ (.mem z M) (2^198)) :
    Pf Γ (swap S τ i j) (2^200) := by
  have x := Switch.left (B:=tripleF S τ j i) (write h a p r l) (Switch.incSmall S τ i j)
  exact pad (Switch.left (B:=Switch.fixed S τ i j) x (Switch.swapSmall S τ i j)) (by decide)

private theorem excludes (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (u : Pf Γ (.mem τ c) 512) (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot 9201 :=
  ap (projections E h a).2.1 u

theorem low (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (u : Pf Γ (.mem τ c) 512) (a : Pf Γ (swap S τ i j) 512) :
    Pf Γ (.eq i j) 9300 := by
  have p : Pf (incident S τ i j :: Γ) .bot 9221 := by
    let R := incident S τ i j
    let A := tripleF S τ i j
    let B := tripleF S τ j i
    have e := E.push R
    exact Switch.casesIncident (get (d:=0) (u:=R) List.mem_cons_self) (of_decide_eq_true rfl)
      (excludes (e.push A) (extra A (extra R h)) (extra A (extra R u)) (get List.mem_cons_self))
      (excludes (e.push B) (extra B (extra R h)) (extra B (extra R u)) (get List.mem_cons_self))
  have l : Pf (Switch.fixed S τ i j :: Γ) (Switch.fixed S τ i j) 0 := get List.mem_cons_self
  exact pad (Switch.split a (of_decide_eq_true rfl) (Switch.fromFalse p (of_decide_eq_true rfl))
    (l.left (Order.fits (Switch.fixSmall S τ i j)))) (by decide)

end Table

theorem Swaps.index (s : Swaps Γ S) (a : Pf Γ (swap S τ i j) 512)
    (b : Pf Γ (.mem i τ) 512) : Pf Γ (.mem j τ) (2^200) := by
  have h : Pf (incident S τ i j :: Γ) (.mem j τ) (2^199) :=
    s.below (Force.addContext Γ (incident S τ i j)) (i:=i) (get List.mem_cons_self)
  let P := Switch.fixed S τ i j
  have l : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have r := l.left (Order.fits (Switch.fixSmall S τ i j))
  have z := ap ((s.eq.push P).mem r ((s.eq.push P).refl τ)) (extra P b)
  exact pad (Switch.split a (of_decide_eq_true rfl) h z) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
