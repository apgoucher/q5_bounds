import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicTree
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll

/-! # Outer implication and quantifier slots of a logical pattern

Opening a connective records both the syntax of its children and
the numerical equations needed to invoke the decoder at that slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Propositional (law combine)
variable {n d k : Nat} {Γ : List (HF.Formula n)} {X Y Z W U D x y t z a b c σ : Fin n}
    {p q : Pattern}

def Imp (Γ : List (HF.Formula n)) (a x y : Fin n) : Prop :=
  ∃ t r, Pf Γ (number x) 0 ∧ Pf Γ (number y) 0 ∧
    Pf Γ (numeralF t 7) 0 ∧ Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF x y r) 0

def UnaryAt (Γ : List (HF.Formula n)) (k : Nat) (a x : Fin n) : Prop :=
  ∃ t, Pf Γ (number t) 0 ∧ Pf Γ (number x) 0 ∧
    Pf Γ (numeralF t k) 0 ∧ Pf Γ (pairF t x a) 0

theorem Read.impOut (h : Read Γ X Y Z W (.node (.lit 7) (.node p q)) a) :
    ∃ u v, Imp Γ a u v ∧ Read Γ X Y Z W p u ∧ Read Γ X Y Z W q v := by
  cases h with
  | pair _ _ outer hl hr =>
    cases hl with
    | lit t =>
      cases hr with
      | pair nu nv inner hu hv => exact ⟨_,_,⟨_,_,nu,nv,t,outer,inner⟩,hu,hv⟩

theorem Read.unaryOut (h : Read Γ X Y Z W (.node (.lit k) p) a) :
    ∃ u, UnaryAt Γ k a u ∧ Read Γ X Y Z W p u := by
  cases h with
  | pair nt nu outer hl hr =>
    cases hl with
    | lit t => exact ⟨_,⟨_,nt,nu,t,outer⟩,hr⟩

theorem Read.xEq (h : Read Γ X Y Z W .x a) : a = X := by cases h; rfl
theorem Read.yEq (h : Read Γ X Y Z W .y a) : a = Y := by cases h; rfl
theorem Read.zEq (h : Read Γ X Y Z W .z a) : a = Z := by cases h; rfl
theorem Read.wEq (h : Read Γ X Y Z W .w a) : a = W := by cases h; rfl

theorem Imp.left (h : Imp Γ a x y) : Pf Γ (number x) 512 := by
  obtain ⟨_,_,u,_⟩ := h
  exact pad u (by decide)

theorem Imp.right (h : Imp Γ a x y) : Pf Γ (number y) 512 := by
  obtain ⟨_,_,_,u,_⟩ := h
  exact pad u (by decide)

theorem UnaryAt.child (h : UnaryAt Γ k a x) : Pf Γ (number x) 512 := by
  obtain ⟨_,_,u,_⟩ := h
  exact pad u (by decide)

namespace Distribution

theorem impLaw (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : Imp Γ a x y) :
    Pf Γ (((sat U D x σ).imp (sat U D y σ)).imp (sat U D a σ)) (2^233 + 24) := by
  have nx := h.left
  have ny := h.right
  obtain ⟨_,_,_,_,tag,outer,inner⟩ := h
  have w := Gate.binary (D:=D) 7 (by decide) A G live na nx ny tag outer inner
  exact w.right (fit (by simp only [combine,depth_and,depth,satDepth]; decide))

theorem allLaw (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (h : UnaryAt Γ 9 a x) :
    Pf Γ ((sat U D a σ).imp (onStacks U D x σ)) (2^233 + 24) ∧
    Pf Γ ((onStacks U D x σ).imp (sat U D a σ)) (2^233 + 24) := by
  obtain ⟨_,nt,nx,tag,outer⟩ := h
  have w := Gate.universal (D:=D) A G live na (pad nt (by decide)) (pad nx (by decide)) tag outer
  have b : price (law (sat U D a σ) (onStacks U D x σ)) ≤ Strong.K := by
    have s := onStacksSize U D x σ
    apply fit
    simp only [law,depth_and,depth,satDepth]
    omega
  exact ⟨w.left b,w.right b⟩

end Distribution

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
