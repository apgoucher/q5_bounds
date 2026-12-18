import Q5Bounds.Q5.Lower.Frontend.CodeRowInput

/-! # Deriving three fields of the ordinary row from the internal unpairing law

The numeral witnesses come from the actual decoder book. Membership
transport and reflexivity use only the background equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open DecoderArithmetic (Closed unpair)
open Recognize (fields packet whereAt)
open Prepared (telescope shiftSlots)

private theorem withLabels {h k v j : Fin n} (ρ : Fin 10 → Fin n)
    (refl : D Γ (Quantified.reflexive n) 0) (a : Closed Γ labels)
    (outer : PairRow Γ h j (ρ 4)) (inner : PairRow Γ k v j) :
    D Γ (rename ρ packet) (B+555) := by
  let g := shiftSlots n 4
  let u := andF (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (number 0))
  let Θ := u :: Γ.map (rename g)
  have i : Force.extend g Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have p : D Γ (telescope n 4 u) B := by
    unfold Closed labels at a
    simp only [telescope,Line.rename_ex,ladder,Line.rename_and,Line.rename_num] at a
    exact a
  have s : D Θ u 0 := ax List.mem_cons_self
  have prior : depth (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2)) ≤ 900 := by
    have low := Recognize.numeralSize (i:=28) (by decide) (3 : Fin (n+4))
    have st : depth (successor (3 : Fin (n+4)) 2) ≤ 8 := of_decide_eq_true rfl
    rw [depth_and]
    omega
  have lim : depth u ≤ 950 := by
    have x : depth (triple (successor (2 : Fin (n+4)) 1) (successor 1 0) (number 0)) ≤ 100 :=
      of_decide_eq_true rfl
    unfold u
    rw [depth_and]
    omega
  have low : price u ≤ cap := by unfold price cap; omega
  have l := s.left low
  have t := s.right low
  have innerLow : price (andF (numeralF (3 : Fin (n+4)) 28) (successor 3 2)) ≤ cap :=
    by unfold price cap; omega
  have r : D Θ (Quantified.reflexive (n+4)) 0 := carry i refl
  have f : ∀ x, D Θ (.eq x x) B :=
    fun x => (r.allE x).enlarge (of_decide_eq_true rfl) (by decide)
  have b := outer.map i
  have c := inner.map i
  have w : D Θ (rename g (rename ρ packet)) (B+360) := by
    rw [Line.rename_comp]
    exact pack (g ∘ ρ) (a:=3) (b:=2) (c:=1) (t:=0) f
      b.left c.left c.right b.pair c.pair
      ((l.left innerLow).enlarge le_rfl (by decide))
      ((l.right innerLow).enlarge le_rfl (by decide))
      (t.enlarge le_rfl (by decide))
  have lim' : price (telescope n 4 u)+64 ≤ cap := by
    rw [price,Prepared.telescopeDepth]
    unfold cap
    omega
  exact (Prepared.openBlock p w lim' (room ρ)).enlarge
    le_rfl (by decide)

open private DecoderArithmetic.Closed.map from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem unpack {Ξ : List (HF.Formula 5)} (a : Closed (opened Ξ) unpair)
    (r : D (opened Ξ) (Quantified.reflexive 10) 0) :
    D (opened Ξ) packet (B+753) := by
  have l : Closed (opened Ξ) labels := (fromBook Ξ).enlarge le_rfl (by decide)
  have num : D (opened Ξ) (number 4) B := (numeric Ξ).1.enlarge le_rfl (by decide)
  rw [← renameId packet]
  apply split (d:=654) id a num
  intro m₁ Δ₁ f₁ i₁ h j outer
  apply split (d:=555) _ (DecoderArithmetic.Closed.map a i₁) outer.right
  intro m₂ Δ₂ f₂ i₂ k v inner
  have refl : D Δ₂ (Quantified.reflexive m₂) 0 := carry i₂ (carry i₁ r)
  exact withLabels (f₂ ∘ (f₁ ∘ id)) refl (DecoderArithmetic.Closed.map (DecoderArithmetic.Closed.map l i₁) i₂)
    (outer.map i₂) inner

variable {Ξ : List (HF.Formula 5)}

theorem fromArithmetic (e : Order.EqEnv Ξ) (h : Closed (opened Ξ) unpair) :
    D (opened Ξ) packet Recognize.budget ∧
    D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget := by
  have a := liftEquality (openedAt Ξ) e
  have b := liftEquality (Recognize.into (opened Ξ) 7 fields) a
  have s : D (opened Ξ) (Quantified.reflexive 10) 0 := ax a.r
  have r : D (whereAt Ξ) (Quantified.reflexive 17) 0 := ax b.r
  exact ⟨(unpack h s).enlarge le_rfl (by decide),r.enlarge le_rfl (Nat.zero_le _),
    (membership b).enlarge le_rfl (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Input
end
