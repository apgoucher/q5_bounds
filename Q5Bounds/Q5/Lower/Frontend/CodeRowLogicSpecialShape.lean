import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBridge
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

/-! # Reading the substitution query off the parsed implication

The request orders its two operands as body and instance. This reverses
the register order in the existential introduction case.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}

structure Spine (Γ : List (HF.Formula n)) (j : Nat) (a x y t r l u : Fin n) : Prop where
  outer : Parts Γ t r a
  tag : AddSeed.Pf Γ (numeralF t 7) 24
  mid : Parts Γ (if j = 20 then l else y) (if j = 20 then y else l) r
  inner : Parts Γ u x l
  binder : AddSeed.Pf Γ (numeralF u (if j = 20 then 9 else 10)) 24

def Request (Γ : List (HF.Formula n)) (j : Nat) (a x y : Fin n) :=
  ∃ t r l u, Spine Γ j a x y t r l u

theorem Shape.allQuery (s : Shape Γ a x y 20) : Request Γ 20 a x y := by
  obtain ⟨z,w,b⟩ := s
  change Read Γ x y z w (.node (.lit 7) (.node (.node (.lit 9) .x) .y)) a at b
  cases b with
  | pair nt nr outer h k =>
    cases h with
    | lit t =>
      cases k with
      | pair nl ny mid m q =>
        cases q
        cases m with
        | pair nu nx inner i b =>
          cases b
          cases i with
          | lit u =>
            exact ⟨_,_,_,_,⟨nt.arithmetic,nr.arithmetic,outer.arithmetic⟩,
              t.arithmetic,⟨nl.arithmetic,ny.arithmetic,mid.arithmetic⟩,
              ⟨nu.arithmetic,nx.arithmetic,inner.arithmetic⟩,u.arithmetic⟩

theorem Shape.someQuery (s : Shape Γ a x y 23) : Request Γ 23 a y x := by
  obtain ⟨z,w,b⟩ := s
  change Read Γ x y z w (.node (.lit 7) (.node .x (.node (.lit 10) .y))) a at b
  cases b with
  | pair nt nr outer h k =>
    cases h with
    | lit t =>
      cases k with
      | pair nx nl mid q m =>
        cases q
        cases m with
        | pair nu ny inner i b =>
          cases b
          cases i with
          | lit u =>
            exact ⟨_,_,_,_,⟨nt.arithmetic,nr.arithmetic,outer.arithmetic⟩,
              t.arithmetic,⟨nx.arithmetic,nl.arithmetic,mid.arithmetic⟩,
              ⟨nu.arithmetic,ny.arithmetic,inner.arithmetic⟩,u.arithmetic⟩

theorem Spine.bounds (A : Base Γ) (nl : AddSeed.Pf Γ (number L) 0)
    (s : Spine Γ j a x y t r l u) (na : AddSeed.Pf Γ (number a) 48)
    (la : AddSeed.Pf Γ (.mem a L) (2^224)) :
    Small Γ L x (2^230) ∧ Small Γ L y (2^230) := by
  have b := s.mid.below A nl s.outer.right (s.outer.below A nl na la).2
  by_cases h : j = 20
  · have c := s.mid
    simp only [h,↓reduceIte] at b c
    exact ⟨smallOf A nl s.inner.right (s.inner.below A nl c.left b.1).2 (by decide),
      smallOf A nl c.right b.2 (by decide)⟩
  · have c := s.mid
    simp only [h,↓reduceIte] at b c
    exact ⟨smallOf A nl s.inner.right (s.inner.below A nl c.right b.2).2 (by decide),
      smallOf A nl c.left b.1 (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
