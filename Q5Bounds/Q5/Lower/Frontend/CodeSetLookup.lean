import Q5Bounds.Q5.Lower.Frontend.CodeSetLine
import Q5Bounds.Q5.Lower.Frontend.CodeSetChild

/-! # Retaining the earlier-line rule under arbitrary new slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction CodeInduction.Line
open Source.Forcing Source.Forcing.Arithmetic.Test
open Line.Ground (invariantF beforeF lineF rotate premise)
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {Ξ : List (HF.Formula 5)}

def slots : Fin 6 → Fin 8 := Fin.succ ∘ Fin.succ

theorem rowFrame (Ξ : List (HF.Formula 5)) : Frame (Row.context Ξ) slots := by
  have use (u : HF.Formula 8) (h : u ∈ Row.context Ξ) : D (Row.context Ξ) u 0 :=
    (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl
  refine ⟨use Row.earlier (.tail _ (.tail _ (.tail _ List.mem_cons_self))), ?_, ?_⟩
  · have a := use Row.acceptable (.tail _ (.tail _ List.mem_cons_self))
    rw [Row.acceptable,Line.rename_comp] at a
    exact a
  · have a := use Row.book (.tail _ List.mem_cons_self)
    rw [Row.book,Line.rename_comp,Atomic.mapFive] at a
    exact a

private theorem carry {ι : Fin n → Fin m} (inc : Force.extend ι Γ Δ)
    {p : HF.Formula n} (a : D Γ p 0) : D Δ (rename ι p) 0 := by
  apply (a.subst ι).weaken
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact inc u hu

theorem Frame.map {ι : Fin n → Fin m} (f : Frame Γ s) (inc : Force.extend ι Γ Δ) :
    Frame Δ (ι ∘ s) := by
  have a := carry inc f.prev
  have b := carry inc f.checked
  have c := carry inc f.valid
  rw [Line.rename_comp] at a
  rw [screen,Line.rename_comp] at b
  rw [book,Line.rename_comp,Atomic.mapFive] at c
  exact ⟨a,b,c⟩

/-- Both uses of the induction hypothesis share the same assignment. The
implication clause of the decoder is used only on the second line. -/
theorem Frame.application (f : Frame Γ s) {l r a b c σ : Fin n}
    (hl : D Γ (.mem l (s 0)) d) (hr : D Γ (.mem r (s 0)) d)
    (left : D Γ (active s l a σ) d) (right : D Γ (active s r b σ) d)
    (clause : D Γ ((answer s b σ).imp ((answer s a σ).imp (answer s c σ))) d) :
    D Γ (answer s c σ) (d+51) :=
  ((clause.mp (f.child r b σ hr right)).mp (f.child l a σ hl left)).enlarge
    (max_le (max_le le_rfl le_rfl) le_rfl) (by omega)

/-- Substitution may change both the formula and the assignment. -/
theorem Frame.substitution (f : Frame Γ s) {l a b σ τ : Fin n}
    (hl : D Γ (.mem l (s 0)) d) (test : D Γ (active s l a τ) d)
    (agreement : D Γ ((answer s a τ).imp (answer s b σ)) d) :
    D Γ (answer s b σ) (d+50) :=
  (agreement.mp (f.child l a τ hl test)).enlarge (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end
