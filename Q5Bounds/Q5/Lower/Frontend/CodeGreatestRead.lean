import Q5Bounds.Q5.Lower.Frontend.CodeGreatestSyntax

/-! # Reading the pointwise laws at arbitrary slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem schemaAt (P : HF.Formula (k+2)) (σ : Fin k → Fin n) (M G : Fin n) :
    rename (Fin.cases M (Fin.cases G σ)) (PathSeparate.schema P) =
      ex (defines P (lift σ) M.succ G.succ 0) := by
  simp only [PathSeparate.schema,defines,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases M (Fin.cases G σ))) : Fin (k+4) → Fin (n+2)) ∘
      PathSeparate.indices (k+1) = Fin.cases 0 (Fin.cases G.succ.succ (lift (lift σ))) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [e]; rfl

theorem separate (a : k ≤ 8) (s : depth P ≤ 1000)
    (h : Order.closed n (PathSeparate.sepF P) ∈ Γ) (σ : Fin k → Fin n) (M G : Fin n) :
    Pf Γ (ex (defines P (lift σ) M.succ G.succ 0)) 20 := by
  rw [← schemaAt]
  exact pad (PathSeparate.reopen P (by omega) s M (Fin.cases G σ) h) (by omega)

theorem atPoint (s : depth P ≤ 1000) (h : Pf Γ (defines P σ M G D) d) (x : Fin n) :
    Pf Γ (iffF (.mem x D) (step P σ M G x)) (d+2) := by
  have l : price (defines P σ M G D) ≤ K := by rw [price,depDefines]; unfold K; omega
  have t := (h.allE x).enlarge (max_le le_rfl l) le_rfl
  simp only [iffF,Line.rename_and,rename,renStep] at t
  exact t

theorem directions (s : depth P ≤ 1000) (h : Pf Γ (defines P σ M G D) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x D).imp (step P σ M G x)) (d+26) ∧
      Pf Γ ((step P σ M G x).imp (.mem x D)) (d+26) := by
  have l : price (iffF (.mem x D) (step P σ M G x)) ≤ K := by
    simp only [iffF,price,depth_and,depth,depStep,K]; omega
  exact ⟨(atPoint s h x).left l,(atPoint s h x).right l⟩

theorem postAt (s : depth P ≤ 1000) (h : Pf Γ (post P σ M G) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x G).imp (step P σ M G x)) (d+2) := by
  have l : price (post P σ M G) ≤ K := by rw [price,depPost]; unfold K; omega
  have t := (h.allE x).enlarge (max_le le_rfl l) le_rfl
  rw [rename,renStep] at t
  exact t

theorem subAt (h : Pf Γ (sub G J) d) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x G).imp (.mem x J)) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

theorem maximalAt (s : depth P ≤ 1000) (h : Pf Γ (largest P σ M J) d) (G : Fin n) :
    Pf Γ ((post P σ M G).imp (sub G J)) (d+2) := by
  have l : price (largest P σ M J) ≤ K := by rw [price,depLargest]; unfold K; omega
  have t := (h.allE G).enlarge (max_le le_rfl l) le_rfl
  rw [rename,renPost,renSub] at t
  exact t

theorem grow (s : depth P ≤ 1000) (h : Pf Γ (monotone P σ M) d)
    (a : Pf Γ (sub G H) e) {l : Nat} (b : Pf Γ (step P σ M G x) l) :
    Pf Γ (step P σ M H x) (max (max (d+4) e + 3) l + 1) := by
  have l₁ : price (monotone P σ M) ≤ K := by rw [price,depMono]; unfold K; omega
  have f := (h.allE G).enlarge (max_le le_rfl l₁) le_rfl
  have z : Pf Γ (.all ((sub G.succ 0).imp
      (promote P (lift σ) M.succ G.succ 0))) (d+2) := by
    rw [rename,rename,renSub,renPromote] at f
    exact f
  have l₂ : price (.all ((sub G.succ 0).imp (promote P (lift σ) M.succ G.succ 0))) ≤ K := by
    simp only [price,K,sub,promote,depth,depStep]; omega
  have a' := (z.allE H).enlarge (max_le le_rfl l₂) le_rfl
  rw [rename,renSub,renPromote] at a'
  have u : Pf Γ (promote P σ M G H) (max (d+4) e + 1) := ap a' a
  have l₃ : price (promote P σ M G H) ≤ K := by
    simp only [price,K,promote,depth,depStep]; omega
  have t := (u.allE x).enlarge (max_le le_rfl l₃) le_rfl
  rw [rename,renStep,renStep] at t
  exact ap t b

end Q5Bounds.Frontend.SetProof.Greatest
end
