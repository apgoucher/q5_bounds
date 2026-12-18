import Q5Bounds.Q5.Lower.Frontend.CodeEquationChoice

/-! # Reading a certificate from three nested collections -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {s u v D L H : Fin n}

private theorem choose {a b i : Fin n} {r : HF.Formula (n+2)} {q : HF.Formula n}
    (h : Pf Γ (forEach a b r) d) (hi : Pf Γ (.mem i a) d)
    (hr : depth (forEach a b r) ≤ 100) (hq : depth q ≤ 100)
    (next : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ (.mem 0 b.succ) 24 →
      Pf Ξ (rename (Fin.cases 0 (Fin.succ ∘ atSlot i)) r) 24 →
      Pf Ξ (rename Fin.succ q) e) :
    Pf Γ q (max (d+3) e + 48) := by
  have s := Mem.cap hr (by decide)
  have spec := (h.allE i).enlarge (max_le le_rfl s) le_rfl
  rw [rename,Line.rename_ex,Line.rename_and] at spec
  let u := andF (.mem 0 b.succ) (rename (Fin.cases 0 (Fin.succ ∘ atSlot i)) r)
  have bdy : Pf Γ (ex u) (d+3) := pad (ap spec hi) (by omega)
  have room : price (ex u) + 64 ≤ K := by
    rw [forEachDepth] at hr
    simp only [K,price,u,depth_ex,depth_and,depth_rename,depth]; omega
  have a' : Pf (bind Γ u) u 0 := get List.mem_cons_self
  have cap : price u ≤ K := by simp only [price,depth_ex] at room ⊢; omega
  exact bdy.exE (next liftBind (a'.left cap) (a'.right cap)) room (Mem.cheap hq (by decide))

/-- An entry of a good graph in the filtered double union survives
in the new graph. This condition concerns arbitrary triples. -/
def Retain (Γ : List (HF.Formula n)) (w : Site n) (L H : Fin n) : Prop :=
  ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g s u v,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g s u v) 1024 →
    Pf Ξ (tripleF (f H) s u v) (2^230)

theorem Retain.map (h : Retain Γ w L H) (i : Force.extend f Γ Δ) :
    Retain Δ (w.map f) (f L) (f H) := fun j => h (Force.comp i j)

theorem keepTable (i : Force.extend f Γ Δ) (h : Pf Γ (table w D L) d) :
    Pf Δ (table (w.map f) (f D) (f L)) d := carry i h

private theorem readCell {W U : Fin n} (h : Retain Γ w L H)
    (r : Pf Γ (row w D s u W) 24)
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (j : Pf Γ (.mem v D) 512) (e : Pf Γ (eqAt w s u v) 512) :
    Pf Γ (tripleF H s u v) (2^230+48) := by
  apply pad (choose (e:=2^230) (q:=tripleF H s u v)
    (pad r (by decide : 24 ≤ 512)) j ((rowDepth ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i t c
  have k : Pf Ξ ((eqAt (w.map Fin.succ) s.succ u.succ v.succ).imp
      (cert (w.map Fin.succ) 0 s.succ u.succ v.succ)) 24 := c
  have g := ap k (EqLogic.carryEq i e)
  have cap := Mem.cap (certDepth (w.map Fin.succ) 0 s.succ u.succ v.succ) (by decide)
  exact h i U.succ W.succ 0 s.succ u.succ v.succ (carry i a) (carry i b) t
    (pad (g.left cap) (by decide)) (pad (g.right cap) (by decide))

private theorem readRow {U : Fin n} (h : Retain Γ w L H)
    (r : Pf Γ (block w D s U) 24) (a : Pf Γ (.mem U L) 24)
    (i : Pf Γ (.mem u D) 512) (j : Pf Γ (.mem v D) 512)
    (e : Pf Γ (eqAt w s u v) 512) : Pf Γ (tripleF H s u v) (2^230+96) := by
  apply pad (choose (e:=2^230+48) (q:=tripleF H s u v)
    (pad r (by decide : 24 ≤ 512)) i ((blockDepth ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ f t c
  exact readCell (D:=D.succ) (s:=s.succ) (u:=u.succ) (v:=v.succ) (h.map f) c
    (U:=U.succ) (W:=0) (carry f a) t (carry f j) (EqLogic.carryEq f e)

set_option maxHeartbeats 520000 in
theorem lookup (h : Retain Γ w L H) (r : Pf Γ (table w D L) 512)
    (k : Pf Γ (valid w s) 512) (i : Pf Γ (.mem u D) 512) (j : Pf Γ (.mem v D) 512)
    (e : Pf Γ (eqAt w s u v) 512) : Pf Γ (tripleF H s u v) (2^230+144) := by
  apply pad (choose (e:=2^230+96) (q:=tripleF H s u v)
    r k ((tableDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ f t c
  exact readRow (D:=D.succ) (s:=s.succ) (u:=u.succ) (v:=v.succ) (h.map f) c
    (U:=0) t (carry f i) (carry f j) (EqLogic.carryEq f e)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
