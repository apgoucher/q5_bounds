import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective

/-! The compiled address is a nest of pair graphs. Open two slots at
a time, so every use of the witness passes through the actual pair
graph, including its numerical output guard. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem litEq (z : Fin n) :
    Grow.litPair z = ex (ex (andF (numeralF 1 0)
      (andF (numeralF 0 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem addressEq (a i : Fin n) :
    address a i = ex (ex (andF (numeralF 1 0)
      (andF (Grow.mid a.succ.succ 0) (pairF 1 0 i.succ.succ)))) :=
  Grow.codeEq a i

theorem litMap (f : Fin n → Fin m) (z : Fin n) :
    rename f (Grow.litPair z) = Grow.litPair (f z) := by
  rw [Grow.litPair, Children.renameTerm, SetArithmetic.two_map, Grow.litPair]

theorem midMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (Grow.mid x z) = Grow.mid (f x) (f z) := by
  rw [Grow.mid, Children.renameTerm, SetArithmetic.two_map, Grow.mid]

theorem litSize (z : Fin n) : depth (Grow.litPair z) ≤ 2000 := by
  rw [litEq]
  simp only [depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem midSize (a z : Fin n) : depth (Grow.mid a z) ≤ 2000 := by
  rw [Grow.midEq]
  simp only [litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem addrSize (a z : Fin n) : depth (address a z) ≤ 2000 := by
  rw [addressEq]
  simp only [Grow.midEq, litEq, depth_ex, depth_and, Commutative.pairDepth, numeralF, empty, depth]
  exact of_decide_eq_true rfl

theorem openTwo {P Q R : HF.Formula (n+2)} {T : HF.Formula n}
    (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 2000) (st : depth T ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 →
      Pf Δ (rename (Prepared.shiftSlots n 2) T) e) :
    Pf Γ T (max d (e+96)+3) := by
  let h₀ := andF P (andF Q R)
  have g : Pf (h₀ :: Γ.map (rename (Prepared.shiftSlots n 2))) h₀ 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=h₀) (v:=T) h ?_
    (room (sm.trans (by decide))) (room (st.trans (by decide)))
  rw [depth_ex,depth_ex] at sm
  have b := fit (p:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := fit (p:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c)

theorem addressNumber (a₁ : Pf Γ (address a i) 0) : Pf Γ (number i) 2200 := by
  have s := addrSize a i
  rw [addressEq] at a₁ s
  refine pad (openTwo (T:=number i) (e:=2048) a₁ s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ _ _ _ g
  rw [Line.rename_number]
  exact Grow.outputGuard (x:=1) (y:=0) (z:=i.succ.succ) g

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
