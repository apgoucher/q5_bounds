import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedBound

/-! # Reusing bounds of subexpressions

Opening a strict guard reveals the computed right endpoint, the
positive difference and their sum equation. All three operations on
expressions use this same elimination rule at the scanner's full depth. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_rename depth_ex depth_and)
open SetArithmetic (rename Slots)
open MP.Witness.Reach (Base)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a : Arg B}
  {x : Fin n}

variable {T : HF.Formula n}

theorem readLt (A : Base Γ) (lt : Pf Γ (ltGraph x (valueAt s.up 0 a)) d)
    (sm : depth (valueAt s.up 0 a) ≤ 12328) (st : depth T ≤ 12340)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {X : Fin m}, Pf Δ (number X) 512 → Pf Δ (.mem (f x) X) 0 →
      Pf Δ (valueAt (Search.Reflection.reindex s f) X a) 24 → Pf Δ (rename f T) e) :
    Pf Γ T (max d e + 67000) := by
  have sz := ltGraphSize x sm
  unfold ltGraph cmp at lt sz
  refine pad (takeOne (T:=T) (e:=e+66800) lt sz st ?_) (by omega)
  intro Δ i ni p
  rw [depth_ex,depth_and] at sz
  have st₁ : depth (rename Fin.succ T) ≤ 12340 := by rw [depth_rename]; exact st
  refine pad (takeOne (T:=rename Fin.succ T) (e:=e+66600) p (by omega) st₁ ?_) (by omega)
  intro Θ j t w
  have value : Pf Θ (valueAt (Search.Reflection.reindex s (Fin.succ ∘ Fin.succ)) 0 a) 24 := by
    rw [Search.Reflection.move] at w
    exact w
  rw [Line.rename_comp]
  have st₂ : depth (rename (Fin.succ ∘ Fin.succ) T) ≤ 12340 := by rw [depth_rename]; exact st
  have ss : depth (addS x.succ.succ 1 0) ≤ 12340 := by
    rw [depth_ex,depth_and] at sz
    omega
  unfold addS at t ss
  refine pad (takeTwo (T:=rename (Fin.succ ∘ Fin.succ) T) (e:=e+66300) t ss st₂ ?_) (by omega)
  intro Ξ k ex' r b
  rw [Line.rename_comp]
  let f := Prepared.shiftSlots (n+2) 2 ∘ (Fin.succ ∘ Fin.succ)
  refine pad (takeOne (T:=rename f T) (e:=e+66000) r (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact st) ?_) (by omega)
  intro Λ l ej v
  rw [Line.rename_comp]
  have u := Force.comp k l
  have j' := Force.comp j u
  have path := Force.comp i j'
  have C := (A.map path).facts
  have E := C.data.basis.env
  have e₁ : Pf Λ (.eq 2 x.succ.succ.succ.succ.succ) 24 := carry l ex'
  have nj := numMove (i:=4) (j:=0) E (Values.num j' ni) ej
  have plus' : Pf Λ (plus 2 1 3) 48 := Unpair.plusMap l b
  have t' := Difference.reverse (i:=0) (x:=2) (t:=1) (y:=3) C.data C.compare C.difference
    nj (pad v (by decide)) plus'
  have le := AddSeed.ap (E.mem e₁ (E.refl 3)) t'
  let R := HF.Formula.mem x.succ.succ.succ.succ.succ 3
  have out := use (Force.comp path (Force.addContext Λ R)) (X:=3)
    (extra R (pad (Unpair.plusNumber plus') (by decide))) (get List.mem_cons_self)
    (extra R (liftGraph u value))
  exact pad (out.inlineProof le) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap.Scan
end
