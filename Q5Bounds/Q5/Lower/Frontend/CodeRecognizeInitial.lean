import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeSplit

/-! # Building the literal initial-line test below tag 28 -/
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
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_number Line.rename_num Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Children.enterTwo from Q5Bounds.Q5.Lower.Frontend.CodeRowActive

def layout (i h k v : Fin n) : Fin 4 → Fin n :=
  Fin.cases v (Fin.cases k (Fin.cases h (fun _ => i)))

def parts : Definable.Formula 4 :=
  .eq (.var 3) (.pair (.var 2) (.pair (.var 1) (.var 0)))

def lowTag : Definable.Formula 4 := .lt (.var 1) (.lit 28)

def shape (i h k v : Fin n) := parts.compile (layout i h k v)

theorem shapeDepth (i h k v : Fin n) : depth (shape i h k v) ≤ 800 := by
  have eq := depth_rename (layout i h k v) (parts.compile id)
  rw [Children.renameFormula] at eq
  exact eq.le.trans (by decide +kernel)

private theorem tagDepth (ρ : Fin 4 → Fin n) : depth (lowTag.compile ρ) ≤ 800 := by
  have eq := depth_rename ρ (lowTag.compile id)
  rw [Children.renameFormula] at eq
  exact eq.le.trans (by decide +kernel)

theorem nextNumeral {a b : Fin n} {k : Nat} (small : k ≤ 30)
    (ha : D Γ (numeralF a k) d) (ab : D Γ (successor a b) d) :
    D Γ (numeralF b (k+1)) (d+36) := by
  have nums : ∀ k : Fin 32, depth (numeralF (0 : Fin 1) k) ≤ 800 := by decide +kernel
  have eq := depth_rename (fun _ : Fin 1 => b) (numeralF 0 (k+1))
  rw [Line.rename_num] at eq
  have hd : depth (numeralF b (k+1)) ≤ 800 := eq.le.trans (nums ⟨k+1,by omega⟩)
  rw [numeralF] at hd ⊢
  refine Deriv.exI a ?_ (room (hd.trans (by decide)))
  rw [Line.rename_and,Line.rename_num]
  have r : depth (numeralF a k) ≤ 800 := by
    rw [depth_ex,depth_and] at hd
    have t := depth_rename (atSlot a) (numeralF 0 k)
    rw [Line.rename_num] at t
    change depth (numeralF a k) = _ at t
    omega
  have h : depth (successor a b) ≤ 800 := of_decide_eq_true rfl
  exact (ha.andI ab (room (by rw [depth_and]; omega))).enlarge le_rfl (by omega)

private theorem below {a : Fin n} (ρ : Fin 4 → Fin n)
    (self : D Γ (.eq (ρ 1) (ρ 1)) d)
    (num : D Γ (numeralF a 28) d) (mem : D Γ (.mem (ρ 1) a) d) :
    D Γ (lowTag.compile ρ) (d+72) := by
  have sz : depth (numeralF a 28) ≤ 800 := by
    have t := depth_rename (fun _ : Fin 1 => a) (numeralF 0 28)
    rw [Line.rename_num] at t
    exact t.le.trans (by decide +kernel)
  have t := tagDepth ρ
  unfold lowTag at t ⊢
  rw [Definable.Formula.compile] at t ⊢
  refine Children.enterTwo (d:=d+48) (ρ 1) a ?_ t
  simp only [Line.rename_and,Definable.Term.compile,Line.rename_num,rename]
  have y := num.andI mem (room (by rw [depth_and,depth]; omega))
  exact (self.andI y (room (by simp only [depth_and,depth]; omega))).enlarge le_rfl (by omega)

private theorem someAt {f : Definable.Formula (m+1)} {x : Fin n}
    (ρ : Fin m → Fin n) (num : D Γ (VonNeumannArithmetic.number x) d)
    (h : D Γ (f.compile (Fin.cases x ρ)) d)
    (b : depth (f.compile (Fin.cases x ρ)) ≤ j) (low : 800 ≤ j) (high : j ≤ 900) :
    D Γ ((Definable.Formula.some f).compile ρ) (d+36) ∧
    depth ((Definable.Formula.some f).compile ρ) ≤ j+6 := by
  have eq : atSlot x ∘ Definable.lift ρ = Fin.cases x ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  have sz := depth_rename (atSlot x) (f.compile (Definable.lift ρ))
  rw [Children.renameFormula,eq] at sz
  have o : depth (VonNeumannArithmetic.number (0 : Fin (n+1))) ≤ 800 := of_decide_eq_true rfl
  have u : depth (VonNeumannArithmetic.number x) ≤ 800 := of_decide_eq_true rfl
  rw [Definable.Formula.compile]
  have bound : depth (ex (andF (VonNeumannArithmetic.number 0) (f.compile (Definable.lift ρ)))) ≤ j+6 := by
    rw [depth_ex,depth_and]
    omega
  refine ⟨Deriv.exI x ?_ (room (bound.trans (by omega))),bound⟩
  rw [Line.rename_and,Line.rename_number,Children.renameFormula,eq]
  exact (num.andI h (room (by rw [depth_and]; omega))).enlarge le_rfl (by omega)

theorem initialAt {i t k v a : Fin n} (header : D Γ (VonNeumannArithmetic.number t) d)
    (tag : D Γ (VonNeumannArithmetic.number k) d) (payload : D Γ (VonNeumannArithmetic.number v) d)
    (fields : D Γ (shape i t k v) d) (self : D Γ (.eq k k) d)
    (num : D Γ (numeralF a 28) d) (mem : D Γ (.mem k a) d) :
    D Γ (Definable.leaf.compile (fun _ => i)) (d+204) := by
  let ρ : Fin 4 → Fin n := layout i t k v
  let f : Definable.Formula 4 := .and parts lowTag
  have b : depth (f.compile ρ) ≤ 810 := by
    have x : depth (parts.compile ρ) ≤ 800 := shapeDepth i t k v
    have y := tagDepth ρ
    rw [show f = .and parts lowTag from rfl,Definable.Formula.compile,depth_and]
    omega
  have x := below ρ self num mem
  have start : D Γ (f.compile ρ) (d+96) := by
    have small := room (b.trans (by decide))
    exact (fields.andI x small).enlarge le_rfl (by omega)
  have add {w : Fin n} (u : D Γ (VonNeumannArithmetic.number w) d)
      (r : Nat) : D Γ (VonNeumannArithmetic.number w) (d+r) := u.enlarge le_rfl (Nat.le_add_right ..)
  let η : Fin 1 → Fin n := fun _ => i
  let θ : Fin 2 → Fin n := Fin.cases t η
  let ζ : Fin 3 → Fin n := Fin.cases k θ
  obtain ⟨h₁,b₁⟩ := someAt (f:=f) (j:=810) (x:=v) ζ (add payload 96) start b
    (by decide) (by decide)
  obtain ⟨h₂,b₂⟩ := someAt (f:=.some f) (j:=816) (x:=k) θ (add tag 132) h₁ b₁ (by decide) (by decide)
  exact (someAt (f:=.some (.some f)) (j:=822) (x:=t) η (add header 168) h₂ b₂ (by decide) (by decide)).1

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
