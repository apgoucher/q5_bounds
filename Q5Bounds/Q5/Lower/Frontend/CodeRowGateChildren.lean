import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectKey
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveMap

/-! # Identifying the children of the matching connective

Two successful binary tests for the same formula supply two nested
pairs each. First identify their payloads by cancelling the outer
pairs. Transport the inner pair to that common payload, then cancel
again to identify both children. The child codes are the only two
arguments that change when transporting the satisfaction formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf K get ap pad)
open MP (sat satMap satDepth Move testPair)
open MP.Tag (mapPair openCode cancel binaryEq)
open MP.Tag.Shell (injective)
open Propositional (combine)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n op : Nat} {Γ : List (HF.Formula n)} {U D c x y j k s : Fin n}

theorem children (A : Key Γ U D c x y op)
    (r : Pf Γ (rename (Decoder.four D c j k) (binaryF op)) 72) :
    Pf Γ (.eq j x) (2^225) ∧ Pf Γ (.eq k y) (2^225) := by
  have small : op ≤ 28 := by
    have h := A.op
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have both : Pf Γ (andF (.eq j x) (.eq k y)) (2^225-32) := by
    rw [binaryEq] at r
    refine pad (openCode (e:=2^224+5000) (p:=andF (.eq j x) (.eq k y)) small
      r (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f h _ _ _ ov iv
    have t := (A.map h).parse
    rw [binaryEq] at t
    rw [Line.rename_and,rename,rename]
    refine pad (openCode (e:=2^224+4000) (p:=andF (.eq (f j) (f x)) (.eq (f k) (f y)))
      small t (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Δ' g i _ _ _ ou iu
    have B := A.ctx.map (Force.comp h i)
    have eq := (cancel injective B (mapPair i ov) ou).2
    have q := MP.Tag.changeOutput B eq (mapPair i iv)
    obtain ⟨left,right⟩ := cancel injective B q iu
    rw [Line.rename_and,rename,rename]
    exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)
  exact ⟨pad (both.left (of_decide_eq_true rfl)) (by decide),
    pad (both.right (of_decide_eq_true rfl)) (by decide)⟩

theorem satCombineSize (op : Nat) (U D x y s : Fin n) :
    depth (combine op (sat U D x s) (sat U D y s)) ≤ 200 := by
  unfold combine
  split <;> simp only [depth_and,DecoderLookup.orDepth,satDepth,depth] <;> decide

theorem moveChildren (A : Key Γ U D c x y op)
    (l : Pf Γ (.eq j x) (2^225)) (r : Pf Γ (.eq k y) (2^225))
    (h : Pf Γ (combine op (sat U D j s) (sat U D k s)) 24) :
    Pf Γ (combine op (sat U D x s) (sat U D y s)) (2^225+3200) := by
  let left := Q5Bounds.Choice.SetForcing.Atomic.five U D s j k
  let right := Q5Bounds.Choice.SetForcing.Atomic.five U D s x y
  have E := A.ctx.env
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have a : Order.AtRank.Agree K Γ left right (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨idt U,idt U⟩
    · exact ⟨idt D,idt D⟩
    · exact ⟨idt s,idt s⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have size := satCombineSize op (0 : Fin 5) 1 3 4 2
  have q := Order.AtRank.congr E (combine op (sat 0 1 3 2) (sat 0 1 4 2))
    (by unfold K; omega) _ _ a (by decide)
  simp only [combineMap,satMap] at q
  exact pad (ap q h) (by omega)

theorem matched (A : Key Γ U D c x y op) {j k s : Fin n} :
    Move Γ (andF (testPair c j k (rename (Decoder.four D c j k) (binaryF op)))
      (combine op (sat U D j s) (sat U D k s)))
      (combine op (sat U D x s) (sat U D y s)) (2^225+5000) := by
  intro i q
  let u := andF (testPair c j k (rename (Decoder.four D c j k) (binaryF op)))
      (combine op (sat U D j s) (sat U D k s))
  obtain ⟨t,z,h,_⟩ := MP.parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := MP.parts t h
  obtain ⟨_,read,_,_⟩ := MP.parts p h
  have w := A.map (Force.addContext Γ u)
  obtain ⟨l,r⟩ := children w read
  exact pad (Recognize.close i q (moveChildren w l r z)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
