import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowSteps

/-! # Specializing the fifth field of the decoder book -/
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

open private Line.diagram_depth Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant

private theorem fifth {x y z u v w : HF.Formula m} {ρ : Fin m → Fin n}
    (h : D Γ (rename ρ (andF x (andF y (andF z (andF u (andF v w)))))) 0)
    (b : depth (andF x (andF y (andF z (andF u (andF v w))))) ≤ 950) :
    D Γ (rename ρ v) 120 := by
  have i : depth (rename ρ (andF x (andF y (andF z (andF u (andF v w)))))) ≤ 950 :=
    (depth_rename ..).le.trans b
  simp only [Line.rename_and] at h i
  obtain ⟨_,h₁,b₁⟩ := separate h i
  obtain ⟨_,h₂,b₂⟩ := separate h₁ b₁
  obtain ⟨_,h₃,b₃⟩ := separate h₂ b₂
  obtain ⟨_,h₄,b₄⟩ := separate h₃ b₃
  exact (separate h₄ b₄).1

theorem diagram (f : Children.Frame Γ s) :
    D Γ (rename (three (s 2) (s 3) (s 4)) Line.diagramF) 120 := by
  have h := f.valid
  unfold Children.book Line.bookF at h
  have z := fifth h Line.book_depth
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact z

private theorem takeGuard {p q : HF.Formula (m+1)} {ρ : Fin m → Fin n}
    (f : D Γ (rename ρ (.all (p.imp q))) d) (i : Fin n)
    (g : D Γ (rename (Fin.cases i ρ) p) e) (b : depth (.all (p.imp q)) ≤ 900) :
    D Γ (rename (Fin.cases i ρ) q) (max (d+2) e + 1) ∧ depth q ≤ 900 := by
  have x := f.specialise i (room (b.trans (by decide)))
  rw [rename] at x
  refine ⟨ap x g,?_⟩
  simp only [depth] at b
  omega

private theorem reverseAt {p q : HF.Formula m} {ρ : Fin m → Fin n}
    (f : D Γ (rename ρ (Line.both p q)) d) (b : depth (Line.both p q) ≤ 900) :
    D Γ ((rename ρ q).imp (rename ρ p)) (d+24) := by
  have i := (depth_rename ρ _).le.trans b
  rw [Line.both,Line.rename_and] at f i
  exact f.right (room (i.trans (by decide)))

def atomicAt (s : Fin 6 → Fin n) (a σ : Fin n) :=
  rename (three σ a (s 4)) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms

theorem readDiagram (f : Children.Frame Γ s) {a σ : Fin n}
    (live : D Γ (.mem σ (s 2)) d) (num : D Γ (VonNeumannArithmetic.number a) d) :
    D Γ ((atomicAt s a σ).imp (entry (s 3) a σ)) (max 120 d + 30) := by
  have h := diagram f
  have b := Line.diagram_depth
  unfold Line.diagramF at h b
  obtain ⟨u,r⟩ := takeGuard h σ live b
  obtain ⟨v,t⟩ := takeGuard (e:=d) u a (by rw [Line.rename_number]; exact num) r
  have z := reverseAt v t
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact z.enlarge le_rfl (by omega)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
