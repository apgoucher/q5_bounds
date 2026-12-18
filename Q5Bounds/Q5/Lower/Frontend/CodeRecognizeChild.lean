import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeBlock

/-! # Activating one or two children with the parent's decoder entry -/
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

open Definable (pairAt reach head)
open Quantified (separate)
variable {σ u v i b a : Fin n}

def child (s : Fin 6 → Fin n) (v i b : Fin n) :=
  andF (.mem i (s 0)) (andF (VonNeumannArithmetic.number i)
    (andF (VonNeumannArithmetic.number b) (andF (pairAt reach v i) (pairAt head i b))))

private theorem edgeDepth (t : Definable.Formula 2) (x y : Fin n)
    (h : depth (pairAt t 0 1 : HF.Formula 2) ≤ 800) :
    depth (pairAt t x y) ≤ 800 := by
  have eq := depth_rename (two x y) (pairAt t 0 1)
  rw [Children.renamePairAt] at eq
  exact eq.le.trans h

theorem childDepth (s : Fin 6 → Fin n) (v i b : Fin n) : depth (child s v i b) ≤ 900 := by
  have x := edgeDepth reach v i (by decide +kernel)
  have y := edgeDepth head i b (by decide +kernel)
  have ni : depth (VonNeumannArithmetic.number i) ≤ 800 := of_decide_eq_true rfl
  have nb : depth (VonNeumannArithmetic.number b) ≤ 800 := of_decide_eq_true rfl
  simp only [child,depth_and,depth]
  omega

theorem Anchor.activate (f : Anchor Γ s σ u v d) {τ : Fin n}
    (live : D Γ (.mem τ u) d) (c : D Γ (child s v i b) d) :
    D Γ (.mem i (s 0)) (d+264) ∧ D Γ (Children.active s i b τ) (d+264) := by
  have z := (childDepth s v i b).trans (by decide : 900 ≤ 950)
  obtain ⟨link,h₁,z₁⟩ := separate c z
  obtain ⟨ni,h₂,z₂⟩ := separate h₁ z₁
  obtain ⟨nb,h₃,z₃⟩ := separate h₂ z₂
  obtain ⟨path,hdr,_⟩ := separate h₃ z₃
  have details : Children.Details Γ s i b τ u v (d+96) :=
    ⟨f.table.enlarge le_rfl (by omega),f.key.enlarge le_rfl (by omega),
      live.enlarge le_rfl (by omega),path,hdr⟩
  exact ⟨link.enlarge le_rfl (by omega),details.activate (ni.enlarge le_rfl (by omega))
    (nb.enlarge le_rfl (by omega))⟩

def mpFacts (s : Fin 6 → Fin n) (a σ v l r b f : Fin n) :=
  andF (child s v l b) (andF (child s v r f)
    ((answer s f σ).imp ((answer s b σ).imp (answer s a σ))))

def shiftFacts (s : Fin 6 → Fin n) (a σ u v l b τ : Fin n) :=
  andF (child s v l b) (andF (.mem τ u) ((answer s b τ).imp (answer s a σ)))

private theorem threeDepth {x y z : HF.Formula n}
    (a : depth x ≤ 900) (b : depth y ≤ 900) (c : depth z ≤ 900) :
    depth (andF x (andF y z)) ≤ 950 := by
  simp only [depth_and]
  omega

private theorem project {x y z : HF.Formula n}
    (t : D Γ (andF x (andF y z)) d) (b : depth (andF x (andF y z)) ≤ 950) :
    D Γ x (d+48) ∧ D Γ y (d+48) ∧ D Γ z (d+48) := by
  obtain ⟨l,u,v⟩ := separate t b
  obtain ⟨m,r,_⟩ := separate u v
  exact ⟨l.enlarge le_rfl (by omega),m,r⟩

private theorem join {x y z : HF.Formula n}
    (t : D Γ x d) (u : D Γ y d) (v : D Γ z d) (b : depth (andF x (andF y z)) ≤ 950) :
    D Γ (andF x (andF y z)) (d+48) := by
  have w := u.andI v (room (by rw [depth_and] at b; omega))
  exact (t.andI w (room (b.trans (by decide)))).enlarge le_rfl (by omega)

private theorem putFive {x y z p q : HF.Formula n} (t : D Γ x d) (u : D Γ y d)
    (v : D Γ z d) (w : D Γ p d) (k : D Γ q d)
    (b : depth (andF x (andF y (andF z (andF p q)))) ≤ 950) :
    D Γ (andF x (andF y (andF z (andF p q)))) (d+96) := by
  have z₁ : depth (andF z (andF p q)) ≤ 950 := by
    rw [depth_and,depth_and] at b
    omega
  exact join (t.enlarge le_rfl (Nat.le_add_right _ 48)) (u.enlarge le_rfl (Nat.le_add_right _ 48))
    (join v w k z₁) b

private theorem composeDepth {a b c : HF.Formula n}
    (x : depth a ≤ 800) (y : depth b ≤ 800) (z : depth c ≤ 800) :
    depth (a.imp (b.imp c)) ≤ 900 := by
  simp only [depth]
  omega

private theorem fiveDepth {x y z p q : HF.Formula n} (a : depth x ≤ 800) (b : depth y ≤ 800)
    (c : depth z ≤ 800) (d : depth p ≤ 800) (e : depth q ≤ 900) :
    depth (andF x (andF y (andF z (andF p q)))) ≤ 950 := by
  simp only [depth_and]
  omega

theorem mpAt (s : Fin 6 → Fin n) (a σ u v l r b f : Fin n) :
    Converts s σ u v (mpFacts s a σ v l r b f) (Children.appBody s a σ l r b f) 950 408 := by
  have c := composeDepth (Children.answerDepth s f σ) (Children.answerDepth s b σ)
    (Children.answerDepth s a σ)
  have dep : depth (mpFacts s a σ v l r b f) ≤ 950 :=
    threeDepth (childDepth s v l b) (childDepth s v r f) c
  have out : depth (Children.appBody s a σ l r b f) ≤ 950 :=
    fiveDepth (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Children.activeDepth s l b σ)
      (Children.activeDepth s r f σ) c
  refine ⟨dep,out,?_⟩
  intro Γ h k t
  obtain ⟨left,right,law⟩ := project t dep
  have z := k.grow (Nat.le_add_right h 48)
  obtain ⟨hl,v₁⟩ := z.activate z.assigned left
  obtain ⟨hr,v₂⟩ := z.activate z.assigned right
  exact putFive hl hr v₁ v₂ (law.enlarge le_rfl (by omega)) out

theorem shiftAt (s : Fin 6 → Fin n) (a σ u v i b τ : Fin n) :
    Converts s σ u v (shiftFacts s a σ u v i b τ) (Children.shiftBody s a σ i b τ) 950 360 := by
  have c : depth ((answer s b τ).imp (answer s a σ)) ≤ 900 := by
    have x := Children.answerDepth s b τ
    have y := Children.answerDepth s a σ
    rw [depth]
    omega
  have dep : depth (shiftFacts s a σ u v i b τ) ≤ 950 :=
    threeDepth (childDepth s v i b) (of_decide_eq_true rfl) c
  have out : depth (Children.shiftBody s a σ i b τ) ≤ 950 :=
    threeDepth (of_decide_eq_true rfl) ((Children.activeDepth s i b τ).trans (by decide)) c
  refine ⟨dep,out,?_⟩
  intro Γ h k t
  obtain ⟨line,live,law⟩ := project t dep
  obtain ⟨link,valid⟩ := (k.grow (Nat.le_add_right h 48)).activate live line
  exact join link valid (law.enlarge le_rfl (by omega)) out

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
