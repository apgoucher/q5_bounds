import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalSplit

/-! # Recovering the excluded theory leaf from the actual packet -/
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

open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private someAt from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeInitial

private def Replace (k : Fin n) (p q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {Γ : List (HF.Formula n)} {e : Nat}, depth p ≤ 2000 → depth q ≤ 2000 →
    D Γ (membershipLaw n) e → D Γ (numeralF k 27) e → D Γ p e → D Γ q (e+d)

variable {k : Fin n}

private theorem Replace.left (a : Replace k p q d) :
    Replace k (andF p r) (andF q r) (d+48) := by
  intro Γ e hp hq l num z
  have bp := room hp
  have bq := room hq
  rw [depth_and] at hp hq
  have u := a (by omega) (by omega) (l.enlarge le_rfl (Nat.le_add_right _ 24))
    (num.enlarge le_rfl (Nat.le_add_right _ 24)) (z.left bp)
  exact (u.andI (z.right bp) bq).enlarge le_rfl (by omega)

private theorem Replace.right (a : Replace k p q d) :
    Replace k (andF r p) (andF r q) (d+48) := by
  intro Γ e hp hq l num z
  have bp := room hp
  have bq := room hq
  rw [depth_and] at hp hq
  have u := a (by omega) (by omega) (l.enlarge le_rfl (Nat.le_add_right _ 24))
    (num.enlarge le_rfl (Nat.le_add_right _ 24)) (z.right bp)
  exact ((z.left bp).andI u bq).enlarge le_rfl (by omega)

private theorem Replace.bind {p q : HF.Formula (n+1)} (a : Replace k.succ p q d) :
    Replace k (ex p) (ex q) (d+60) := by
  intro Γ e hp hq l num z
  have x : depth p ≤ 2000 := by rw [depth_ex] at hp; omega
  have y : depth q ≤ 2000 := by rw [depth_ex] at hq; omega
  have v := Quantified.push p (num.subst Fin.succ)
  rw [Line.rename_num] at v
  have u := a x y (Quantified.push p (l.subst Fin.succ)) v
    ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
  exact (z.exE (q:=ex q) (u.exFresh (room hq)) (safe hp) (safe hq)).enlarge le_rfl (by omega)

private theorem Replace.tag (k x : Fin n) : Replace k (.eq x k) (numeralF x 27) 180 := by
  intro Γ e _ _ l num z
  exact moveNumber (by decide) l z num

private def fixedBody : Definable.Formula 3 :=
  .eq (.var 2) (.pair (.var 1) (.pair (.lit 27) (.var 0)))

private theorem turn (i t k v : Fin n) : Replace k (shape i t k v)
    (fixedBody.compile (Fin.cases v (Fin.cases t (fun _ => i)))) 672 := by
  simp only [shape,parts,fixedBody,Definable.Formula.compile,Definable.Term.compile]
  refine Replace.bind (d:=612) ?_
  refine Replace.right (d:=564) ?_
  refine Replace.bind (d:=504) ?_
  refine Replace.bind (d:=444) ?_
  refine Replace.right (d:=396) ?_
  refine Replace.left (d:=348) ?_
  refine Replace.bind (d:=288) ?_
  refine Replace.bind (d:=228) ?_
  refine Replace.left (d:=180) ?_
  exact Replace.tag _ _

theorem fixedTag {i t k v : Fin n}
    (l : D Γ (membershipLaw n) d) (num : D Γ (numeralF k 27) d)
    (header : D Γ (VonNeumannArithmetic.number t) d)
    (payload : D Γ (VonNeumannArithmetic.number v) d)
    (node : D Γ (shape i t k v) d) :
    D Γ (Line.theoryNode.compile (fun _ => i)) (d+744) := by
  let η : Fin 1 → Fin n := fun _ => i
  let θ : Fin 2 → Fin n := Fin.cases t η
  let ρ : Fin 3 → Fin n := Fin.cases v θ
  have b : depth (fixedBody.compile ρ) ≤ 800 := by
    have u := depth_rename ρ (fixedBody.compile id)
    rw [Children.renameFormula] at u
    exact u.le.trans (by decide +kernel)
  have start := turn i t k v ((shapeDepth i t k v).trans (by decide))
    (b.trans (by decide)) l num node
  obtain ⟨h₁,b₁⟩ := someAt (f:=fixedBody) (j:=800) (x:=v) θ
    (payload.enlarge le_rfl (Nat.le_add_right _ 672)) start b (by decide) (by decide)
  exact (someAt (f:=.some fixedBody) (j:=806) (x:=t) η
    (header.enlarge le_rfl (Nat.le_add_right _ 708)) h₁ b₁ (by decide) (by decide)).1

theorem noTheoryTag {Ξ : List (HF.Formula 5)}
    (l : D (whereAt Ξ) (membershipLaw 17) budget) :
    D (numeralF 5 27 :: whereAt Ξ) .bot (budget+745) := by
  let P := numeralF (5 : Fin 17) 27
  have add {w : HF.Formula 17} (h : D (whereAt Ξ) w 96) :
      D (P :: whereAt Ξ) w budget :=
    (Quantified.push P h).enlarge le_rfl (by decide)
  have t := numbers Ξ
  have a := fixedTag (k:=5) (Quantified.push P l)
    ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
    (add t.header) (add t.payload) (add t.node)
  have h := carry (into (opened Ξ) 7 fields) (nonTheory Ξ)
  rw [rename,Children.theoryTag,Line.rename_comp,Children.renameFormula,rename] at h
  exact (ap (Quantified.push P h) a).enlarge le_rfl (by decide)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
