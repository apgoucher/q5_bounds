import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowAtom

/-! # Substitutivity and reflexive equality at term-table entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

def term (s : Fin 6 → Fin n) (σ x v : Fin n) := tripleF (s 4) x σ v

theorem termDepth (s : Fin 6 → Fin n) (σ x v : Fin n) :
    depth (term s σ x v) ≤ 850 := of_decide_eq_true rfl

def substTest (a l r b c P Q e : HF.Formula n) :=
  double a l r b c P Q (P.imp (Q.imp (l.imp e))) (e.imp (b.imp c))

/-- 25. The two term rows allow the equality decoder to identify
their values. The transfer law only needs equality of those values. -/
theorem substitute {a l b c P Q e : HF.Formula n}
    (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800) (hP : depth P ≤ 850)
    (hQ : depth Q ≤ 850) (he : depth e ≤ 800) :
    Closes a (substTest a l r b c P Q e) := by
  unfold substTest
  refine closeDouble ha hl hr hb hc (hP.trans (by decide)) (hQ.trans (by decide))
    (by simp only [depth]; omega) (by simp only [depth]; omega) ?_
  intro Γ u v f t x y
  have eq := ap (ap (ap f u) v) x
  exact (ap (ap t eq) y).enlarge le_rfl (by decide)

def reflexive (n : Nat) : HF.Formula n := .all (.eq 0 0)

def reflTest (s : Fin 6 → Fin n) (a σ x v : Fin n) :=
  andF (.mem σ (s 2)) (andF (VonNeumannArithmetic.number a)
    (andF (VonNeumannArithmetic.number x) (andF (term s σ x v)
      (andF (eqTest s a σ x v) (andF (reflexive n)
        ((entry (s 3) a σ).imp (answer s a σ)))))))

private theorem matrixDepth {i j k l u v f a : HF.Formula n}
    (hi : depth i ≤ 850) (hj : depth j ≤ 850) (hk : depth k ≤ 850)
    (hl : depth l ≤ 850) (hu : depth u ≤ 850) (hv : depth v ≤ 850)
    (hf : depth f ≤ 850) (ha : depth a ≤ 800) :
    depth (andF i (andF j (andF k (andF l (andF u (andF v (f.imp a))))))) ≤ 950 := by
  simp only [depth_and,depth]
  omega

theorem reflDepth (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    depth (reflTest s a σ x v) ≤ 950 :=
  matrixDepth (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (termDepth s σ x v) (eqTestDepth s a σ x v) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (Children.answerDepth s a σ)

/-- 26. Read the fifth book field, using the same term row twice. -/
theorem reflexivity (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    Children.Solves s a σ (reflTest s a σ x v) 950 600 := by
  have dep := reflDepth s a σ x v
  refine ⟨dep,?_⟩
  intro Γ frame i
  obtain ⟨live,h₁,b₁⟩ := separate (ax i) dep
  obtain ⟨na,h₂,b₂⟩ := separate h₁ b₁
  obtain ⟨nx,h₃,b₃⟩ := separate h₂ b₂
  obtain ⟨tr,h₄,b₄⟩ := separate h₃ b₃
  obtain ⟨shape,h₅,b₅⟩ := separate h₄ b₄
  obtain ⟨refl,decode,_⟩ := separate h₅ b₅
  have eq : D Γ (.eq v v) 146 :=
    (refl.allE v).enlarge (of_decide_eq_true rfl) le_rfl
  have input := selfAtom (a:=a) (σ:=σ) (x:=x) (v:=v) (s:=s) (d:=146)
    (nx.enlarge le_rfl (by decide)) (tr.enlarge le_rfl (by decide))
    (shape.enlarge le_rfl (by decide)) eq
  have diag := readDiagram frame (d:=48) (live.enlarge le_rfl (by decide)) na
  exact (ap decode (ap diag input)).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
