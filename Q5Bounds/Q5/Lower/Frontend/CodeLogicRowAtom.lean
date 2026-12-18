import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowDiagram

/-! # Building the equality disjunct of the concrete atomic diagram -/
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
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
open private Line.rename_number Line.rename_or Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem witness {p : HF.Formula (m+1)} (ρ : Fin m → Fin n) (i : Fin n)
    (f : D Γ (rename (Fin.cases i ρ) p) d) (low : depth (ex p) ≤ 850) :
    D Γ (rename ρ (ex p)) (d+12) := by
  rw [Line.rename_ex]
  refine Deriv.exI i ?_ (room ?_)
  · rw [Line.rename_comp]
    have t : atSlot i ∘ Fin.cases 0 (Fin.succ ∘ ρ) = Fin.cases i ρ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [t]
    exact f
  · rw [depth_ex,depth_rename]
    rw [depth_ex] at low
    omega

private theorem skip {p q : HF.Formula n} (h : depth (andF p q) ≤ 850) :
    price (andF p q) ≤ cap ∧ depth q ≤ 850 :=
  ⟨room (h.trans (by decide)),by rw [depth_and] at h; omega⟩

private theorem alternative {a b c : HF.Formula n}
    (h : depth (orF a (andF b c)) ≤ 850) (x : D Γ b d) (y : D Γ c d) :
    D Γ (orF a (andF b c)) (d+26) := by
  change depth ((a.imp .bot).imp (andF b c)) ≤ 850 at h
  have small : depth (andF b c) ≤ 2000 := by rw [depth] at h; omega
  have u := push (a.imp .bot) (x.andI y (room small))
  exact u.impI.enlarge (max_le le_rfl (room (h.trans (by decide)))) (by omega)

private theorem put {a b c f k l t : HF.Formula n}
    (low : depth (andF a (andF b (andF c (andF f (orF k (andF l t)))))) ≤ 850)
    (ha : D Γ a d) (hb : D Γ b d) (hc : D Γ c d) (hf : D Γ f d)
    (hl : D Γ l d) (ht : D Γ t d) :
    D Γ (andF a (andF b (andF c (andF f (orF k (andF l t)))))) (d+122) := by
  obtain ⟨ba,a₁⟩ := skip low
  obtain ⟨bb,a₂⟩ := skip a₁
  obtain ⟨bc,a₃⟩ := skip a₂
  obtain ⟨bf,a₄⟩ := skip a₃
  have z := alternative a₄ hl ht
  exact (ha.andI (hb.andI (hc.andI (hf.andI z bf) bc) bb) ba).enlarge le_rfl (by omega)

def fillings (s : Fin 6 → Fin n) (a σ x v : Fin n) : Fin 7 → Fin n :=
  Fin.cases v (Fin.cases v (Fin.cases x (Fin.cases x (three σ a (s 4)))))

def eqTest (s : Fin 6 → Fin n) (a σ x v : Fin n) :=
  rename (fillings s a σ x v) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt 3 5 3 2)

theorem eqTestDepth (s : Fin 6 → Fin n) (a σ x v : Fin n) :
    depth (eqTest s a σ x v) ≤ 850 := by
  rw [eqTest,depth_rename]
  decide +kernel

private theorem fillDiagram {p : HF.Formula 7} (s : Fin 6 → Fin n) (a σ x v : Fin n)
    (b : depth (ex (ex (ex (ex p)))) ≤ 850)
    (h : D Γ (rename (fillings s a σ x v) p) d) :
    D Γ (rename (three σ a (s 4)) (ex (ex (ex (ex p))))) (d+48) := by
  refine witness _ x (witness _ x (witness _ v (witness _ v h ?_) ?_) ?_) b
  all_goals simp only [depth_ex] at b ⊢; omega

theorem selfAtom {a σ x v : Fin n}
    (num : D Γ (VonNeumannArithmetic.number x) d)
    (term : D Γ (tripleF (s 4) x σ v) d)
    (shape : D Γ (eqTest s a σ x v) d) (self : D Γ (.eq v v) d) :
    D Γ (atomicAt s a σ) (d+170) := by
  have b : depth Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms ≤ 850 :=
    by decide +kernel
  unfold atomicAt
  unfold Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms at b ⊢
  refine fillDiagram (d:=d+122) s a σ x v b ?_
  have low {u : HF.Formula 7} (e : depth (ex (ex (ex (ex u)))) ≤ 850) :
      depth (rename (fillings s a σ x v) u) ≤ 850 := by
    rw [depth_rename]
    simp only [depth_ex] at e
    omega
  have t := low b
  simp only [Line.rename_and,Line.rename_or,Line.rename_number] at t ⊢
  exact put t num num term term shape self

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
