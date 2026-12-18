import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveOpen

/-! # Discharging the premises of the root comparison -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open HistoryAgreement (background)
open Row.MP (sat satMap satAt)
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.numbersAt from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1} {ν : Fin n}
  {s : Fin 6 → Fin n}

private theorem satEq : Prepared.response = sat (0 : Fin 7) 1 4 5 := by
  rw [Prepared.response,Line.Ground.response,Line.rename_comp,Source.Forcing.Decoder.four_map]
  exact satAt 0 1 4 5

private theorem positiveEq : Prepared.positive = positive (6 : Fin 7) := by
  rw [Prepared.positive,Line.Ground.positive,Line.rename_comp]
  rfl

theorem comparison (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (small : depth G ≤ 2^245) (run : Read Ω G) :
    Pf (Prepared.response :: history (background Ω) G) Prepared.positive stageCost := by
  let Θ := history (background Ω) G
  let S := Prepared.response
  let Q := number (4 : Fin 7)
  let R := number (5 : Fin 7)
  let W := empty (5 : Fin 7)
  let Ξ := W :: R :: Q :: S :: Θ
  have h := Prepared.numbersAt (background Ω) G
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt] at h
  have r₁ := Prepared.Field.right h
  have r₂ := Prepared.Field.right r₁
  have r₄ := Prepared.Field.right (Prepared.Field.right r₂)
  have head : Pf Θ (pairAt head 3 4) 120 := Prepared.Field.pf (Prepared.Field.left r₄)
  have zero : Pf Θ W 144 := Prepared.Field.pf
    (Prepared.Field.right (Prepared.Field.right r₄))
  have na : Pf Θ Q 48 := Prepared.Field.pf (Prepared.Field.left r₁)
  have nν : Pf Θ R 72 := Prepared.Field.pf (Prepared.Field.left r₂)
  have ext : Force.extend id Θ Ξ :=
    fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Θ _ hp))))
  have sat₀ : Pf Ξ S 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  unfold S at sat₀
  rw [satEq] at sat₀
  have h₀ := onRoot (n:=7) (Γ:=Ξ) (Ω:=Ω) (G:=G) (ρ:=id) (a:=4) (ν:=5) run ext ((Tag.book inc small).map ext)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) sat₀
    (pad (extra W (extra R (extra Q (extra S head)))) (by decide))
  rw [positiveEq]
  exact pad (((h₀.inlineProof (extra R (extra Q (extra S zero)))).inlineProof
    (extra Q (extra S nν))).inlineProof (extra S na)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
