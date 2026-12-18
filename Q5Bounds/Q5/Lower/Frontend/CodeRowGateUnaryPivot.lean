import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

/-! # Exposing the actual argument of a unary branch

The body may mention the child code under further quantifiers, as in
the two stack clauses. Equality transport is performed on the entire
four-parameter formula, leaving bound argument slots untouched.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open MP.Tag (mapPair cancel openTag)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

theorem oneChild (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0)
    (hk : k ≤ 28) (r : Pf Γ (rename (three D a j) (unaryF k)) 48) :
    Pf Γ (.eq j x) (2^225) := by
  rw [MP.Tag.unaryEq] at r
  refine pad (openTag (p:=.eq j x) (e:=2^224+8) hk r
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h i _ v
  exact (cancel MP.Tag.Shell.injective (C.map h) v (mapPair h outer)).2

theorem moveChild (C : MP.Context Γ U) (h : Pf Γ (.eq j x) (2^225))
    (P : HF.Formula 4) (small : depth P ≤ 500)
    (p : Pf Γ (rename (Decoder.four U D j σ) P) 24) :
    Pf Γ (rename (Decoder.four U D x σ) P) (2^225+6200) := by
  have E := C.env
  have self (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have e : Order.AtRank.Agree K Γ (Decoder.four U D j σ) (Decoder.four U D x σ) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨self U,self U⟩
    · exact ⟨self D,self D⟩
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) E h⟩
    · exact ⟨self σ,self σ⟩
  have q := Order.AtRank.congr E P (by unfold K; omega) _ _ e (by decide)
  exact pad (ap q p) (by omega)

theorem matchOne (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0) (hk : k ≤ 28)
    (P : HF.Formula 4) (small : depth P ≤ 500) (D j σ : Fin n) :
    Move Γ (andF (andF (.mem j a) (rename (three D a j) (unaryF k)))
      (rename (Decoder.four U D j σ) P)) (rename (Decoder.four U D x σ) P) (2^225+6400) := by
  intro h w
  let F := andF (andF (.mem j a) (rename (three D a j) (unaryF k)))
    (rename (Decoder.four U D j σ) P)
  obtain ⟨b,s,size,_⟩ := MP.parts (get (Γ:=F :: Γ) (d:=0) List.mem_cons_self) h
  have B := C.map (Force.addContext Γ F)
  have eq := oneChild (D:=D) (j:=j) B (extra F outer) hk (MP.parts b size).2.1
  exact pad (Recognize.close h w (moveChild B eq P small s)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
