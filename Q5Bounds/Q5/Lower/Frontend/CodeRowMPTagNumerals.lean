import Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalSplit

/-! # Distinct literal tags inside a proof row

If the same slot has a small numeral label and a larger successor
label, the predecessor in the latter belongs to the small numeral.
Finite elimination puts a still smaller label on that predecessor.
This is an external induction on the larger literal. It uses no
induction over the internally decoded line number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

theorem apart {l k : Nat} (A : Context Γ U) (lt : l < k) (hk : k ≤ 28)
    (a : Pf Γ (numeralF x l) 24) (b : Pf Γ (numeralF x k) 24) :
    Pf Γ .bot (4000*k+64) := by
  induction k generalizing n l with
  | zero => omega
  | succ k ih =>
    have h := Recognize.numeralSize (i:=k+1) (by omega) x
    rw [numeralF,depth_ex] at h
    rw [numeralF] at b
    let P := andF (numeralF 0 k) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have w : Pf Δ P 0 := get List.mem_cons_self
    have c : price P ≤ K := fit (by unfold P; omega)
    have f := bind Γ P
    have B := A.map f
    have sm : Pf Δ (.mem 0 x.succ) 536 := by
      have h₀ : AddSeed.Pf (successor 0 x.succ :: Δ) (successor 0 x.succ) 256 :=
        AddSeed.get List.mem_cons_self
      have t := AddAdvance.selfMember (B.facts.data.basis.env.push _) h₀
      exact pad ((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
        (w.right c)) (by decide)
    have pa := carry f a
    rw [Line.rename_num] at pa
    let r := 4000*k+600
    have no : Pf Δ .bot (r+80*l+200) := by
      apply Recognize.belowNumeral (a:=x.succ) (k:=0) (by omega : l ≤ 28)
        (by unfold r; omega) (of_decide_eq_true rfl) (pad (Input.membership B.env) (by unfold r; omega))
        (pad pa (by unfold r; omega)) (pad sm (by unfold r; omega))
      intro i hi
      have kk := ih (B.map (Force.addContext Δ (numeralF 0 i))) (by omega : i < k)
        (by omega) (get List.mem_cons_self) (extra _ (w.left c))
      apply kk.impI.enlarge
      · have d := Recognize.numeralSize (i:=i) (by omega) (0 : Fin (n+1))
        exact max_le le_rfl (fit (by simp only [depth]; omega))
      · unfold r
        omega
    apply (b.exE (q:=.bot) no (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)).enlarge
    · exact le_rfl
    · unfold r
      omega

theorem conflict {l k : Nat} (A : Context Γ U) (ne : l ≠ k)
    (hl : l ≤ 28) (hk : k ≤ 28) (u : Pf Γ (.eq x y) d)
    (a : Pf Γ (numeralF x l) 24) (b : Pf Γ (numeralF y k) 24) :
    Pf Γ .bot (max d 53+120000) := by
  have z := Recognize.moveNumber (x:=x) (y:=y) (i:=k) (d:=max d 53)
    (by omega) (pad (Input.membership A.env) (by omega)) (pad u (by omega)) (pad b (by omega))
  let p := numeralF x k
  have w : Pf (p :: Γ) p 24 := get List.mem_cons_self
  have B := A.map (Force.addContext Γ p)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pad ((apart B lt hk (extra p a) w).inlineProof z) (by omega)
  · exact pad ((apart B gt hl w (extra p a)).inlineProof z) (by omega)

end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
