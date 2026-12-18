import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankGraph
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankUnique

/-! # Compare two recorded ranks using only the induction hypothesis on children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

private theorem one (ih : Pf Γ (prior s) 0) (t₀ : Pf Γ (.mem t s) 24)
    (a : Pf Γ (rank t w) 60) (b : Pf Γ (rank t y) 60) :
    Pf Γ (.eq w y) 62 := by
  have sz : depth (prior s) ≤ 430 := by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega
  have c := (Hit.mk ih sz).atSlot t
  rw [rename,rename,renHolds] at c
  have d := (c.ap t₀).atSlot w
  rw [rename,rename,renRank,rename,renRank,rename] at d
  have h := d.atSlot y
  rw [rename,renRank,rename,renRank,rename] at h
  exact ((h.ap a).ap b).pf

private theorem enter (eq : EqEnv Γ) (same : Pf Γ (.eq w y) 62)
    (a : Pf Γ (step x w) 24) (b : Hit Γ (into v y) 24) :
    Pf Γ (.mem x v) 230 := by
  have ch := eq.substitute (step 0 1) (of_decide_eq_true rfl) (two x w) (two x y)
    (d:=62) (Fin.cases (pad (eq.refl x) (by decide)) (Fin.cases same fun i => i.elim0))
  have r : Hit Γ ((step x y).imp (.mem x v)) 26 := b.atSlot x
  exact pad (r.ap (ap ch a)).pf (by decide)

private theorem send (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (t₀ : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60)
    (sx : Pf Γ (step x w) 24) (b : Pf Γ (rank s v) 0) :
    Pf Γ (.mem x v) 400 := by
  have A := read ⟨b,small (rankSize ..)⟩
  let P := trace 0 s.succ v.succ
  have B := A.opened
  have C := child (atEntry B.left B.right.pf) (t:=t.succ) (Force.carry (added P Γ) t₀)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (into v.succ.succ 0)
  have G := B.left.push D
  rw [renValid] at G
  have e := Force.comp (added P Γ) (added D _)
  have h := Force.carry e ih
  have k := Force.carry e a
  rw [renPrior] at h
  rw [renRank] at k
  have same := one h (Force.carry e t₀) k (output G C.opened.left.pf)
  have got := enter (x:=x.succ.succ) ((eq.next P).next D) same (Force.carry e sx) C.opened.right
  exact pad (A.elim (C.elim (done got)) (of_decide_eq_true rfl)) (by decide)

/-- Read the first trace backwards at x, and the other trace forwards
at the very same child t. Uniqueness is used only on t ∈ s. -/
theorem inclusion : Inclusion := by
  intro n Γ s u v x eq ih a b xu
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j b
  rw [renPrior] at h
  rw [renRank] at k
  have L := C.opened.right.opened
  have got := send (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    h (C.opened.left.push E).pf (output J L.left.pf) L.right.pf k
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
