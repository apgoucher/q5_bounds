import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryPivot
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel

/-! # Matching the unique child of a negation and excluding truth at tag zero

Negation has one child. Its tag check stores precisely the outer pairing
equation, so cancellation recovers that child directly. A false constant
can pass the atomic guard but none of the three alternatives of the
atomic value test.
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

open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

theorem negMatch (C : MP.Context Γ U) (outer : Pf Γ (pairF t x a) 0) {j σ : Fin n} :
    Move Γ (andF (andF (.mem j a) (rename (three D a j) decoder.neg))
      ((sat U D j σ).imp .bot)) ((sat U D x σ).imp .bot) (2^225+6400) := by
  have b := matchOne (k:=4) C outer (by decide) ((sat 0 1 2 3).imp .bot)
    (by rw [depth,satDepth,depth]; decide) D j σ
  rw [rename,satMap,rename,rename,satMap,rename] at b
  exact b

private theorem falseTail (L : Label Γ U a 0) (r : HF.Formula n) :
    Move Γ (andF (orF (tagF 2 a) (tagF 3 a)) r) .bot (2^225) := by
  intro h w
  let P := andF (orF (tagF 2 a) (tagF 3 a)) r
  obtain ⟨c,_,size,_⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  have i := Move.split (L.single 2 (by decide) (by decide)) (L.single 3 (by decide) (by decide))
  exact pad (Recognize.close h w (ap (extra P (i size w)) c)) (by decide)

theorem falseAtom (L : Label Γ U a 0) :
    Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) .bot (2^225+5000) := by
  intro h w
  let P := andF (rename (two D a) decoder.atomic) (rename (Decoder.four U D a σ) decoder.value)
  obtain ⟨_,v,_,size⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  have i := Move.split (L.single 1 (by decide) (by decide)) (falseTail L
    (rename (Decoder.four U D a σ) (entry 1 2 3)))
  simp only [decoder,Line.rename_or,Line.rename_and,tagF,Line.rename_ex,
    Line.rename_number,tagged,Line.rename_num,Line.rename_pair] at v size
  exact pad (Recognize.close h w (ap (extra P (i size w)) v)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
