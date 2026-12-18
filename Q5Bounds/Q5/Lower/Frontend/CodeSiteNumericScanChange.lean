import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanArith

/-! # Changing only the child side of an evaluation law -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

/-- The cost is linear in depth. Independent branches share the same
height allowance. An existential keeps the very same witness. -/
theorem Change.move (h : Change A B P Q) :
    ∀ {Γ : List (HF.Formula n)} {d e}, Included Γ A B d →
    Pf Γ P e → depth P ≤ 4000 → depth Q ≤ 4000 →
    Pf Γ Q (e+d+3200 + depth P * 80) := by
  induction h with
  | same =>
    intro Γ d e u src sa sb
    exact pad src (by omega)
  | entry hk =>
    intro Γ d e u src sa sb
    exact pad (u.liftEntry hk src) (by omega)
  | both h k ih ik =>
    intro Γ d e u src sa sb
    have a := ih u (src.left (fit sa)) (by rw [depth_and] at sa; omega)
      (by rw [depth_and] at sb; omega)
    have b := ik u (src.right (fit sa)) (by rw [depth_and] at sa; omega)
      (by rw [depth_and] at sb; omega)
    exact pad (a.andI b (fit sb)) (by rw [depth_and]; omega)
  | @imp n A B P Q R h ih =>
    intro Γ d e u src sa sb
    have arg : Pf (R::Γ) R 0 := get List.mem_cons_self
    have b := ih (u.map (Force.addContext Γ R)) (ap (extra R src) arg)
      (by rw [depth] at sa; omega) (by rw [depth] at sb; omega)
    exact b.impI.enlarge (max_le le_rfl (fit sb)) (by rw [depth]; omega)
  | @all n A B p q h ih =>
    intro Γ d e u src sa sb
    have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ t => List.mem_map_of_mem t
    have t := src.fresh.enlarge (max_le le_rfl (fit sa)) le_rfl
    have b := ih (u.map lift) t (by rw [depth] at sa; omega) (by rw [depth] at sb; omega)
    exact b.allI.enlarge (max_le le_rfl (fit sb)) (by rw [depth]; omega)
  | @ex n A B p q h ih =>
    intro Γ d e u src sa sb
    have b := ih (u.map (Strong.bind Γ p)) (e:=0) (get List.mem_cons_self)
      (by rw [depth_ex] at sa; omega) (by rw [depth_ex] at sb; omega)
    exact pad (src.exE (q:=VonNeumannArithmetic.ex q) (b.exFresh (fit sb)) (Strong.room sa) (Strong.room sb))
      (by simp only [depth_ex]; omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
