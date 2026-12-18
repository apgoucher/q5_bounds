import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase

/-! Compare independent executions of the pair graph. Congruence
transports the output for coordinate recovery and the inputs for
functionality. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem pairChange (A : Base Γ) (e₁ : Pf Γ (.eq x i) d) (e₂ : Pf Γ (.eq y j) d)
    (e₃ : Pf Γ (.eq z w) d) (g : Pf Γ (pairF x y z) 48) :
    Pf Γ (pairF i j w) (d+5000) := by
  have E := A.facts.data.basis.env
  have h : AddAdvance.Agree Γ (three x y z) (three i j w) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad e₁ (by omega), E.symm e₁⟩
    · exact ⟨pad e₂ (by omega), E.symm e₂⟩
    exact ⟨pad e₃ (by omega), E.symm e₃⟩
  have a := AddAdvance.congrFull E (pairF 0 1 2) (by rw [Commutative.pairDepth]; decide) _ _ h (by omega)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at a
  exact pad (ap a g) (by omega)

theorem pairProject (A : Base Γ) (e₃ : Pf Γ (.eq z w) d)
    (g : Pf Γ (pairF x y z) 48) (h : Pf Γ (pairF i j w) 48)
    (u v : Fin n) (side : (u = x ∧ v = i) ∨ (u = y ∧ v = j)) :
    Pf Γ (.eq u v) (d+2^224+10000) := by
  have E := A.facts.data.basis.env
  have m := pairChange (d:=d+2) A (pad (E.refl x) (by omega))
    (pad (E.refl y) (by omega)) (pad e₃ (by omega)) g
  let P := pairF x y w
  let Q := pairF i j w
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q))
  have t := Tag.Shell.project (x:=x) (y:=y) (z:=w) (i:=i) (j:=j)
    ⟨B.facts,Grow.laws B⟩ (.tail _ List.mem_cons_self) List.mem_cons_self u v side
  exact pad ((t.inlineProof (extra P h)).inlineProof m) (by omega)

theorem pairFunctional (A : Base Γ) (e₁ : Pf Γ (.eq x i) d) (e₂ : Pf Γ (.eq y j) d)
    (g : Pf Γ (pairF x y z) 48) (h : Pf Γ (pairF i j w) 48) :
    Pf Γ (.eq z w) (d+400000) := by
  have E := A.facts.data.basis.env
  have m := pairChange (d:=d+2) A (pad e₁ (by omega))
    (pad e₂ (by omega)) (pad (E.refl z) (by omega)) g
  let P := pairF i j z
  let Q := pairF i j w
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q))
  have t := pairSame (x:=i) (y:=j) (z:=z) (w:=w) B
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((t.inlineProof (extra P h)).inlineProof m) (by omega)

theorem zeroUnique (A : Base Γ) (g : Pf Γ (numeralF x 0) 48)
    (h : Pf Γ (numeralF y 0) 48) : Pf Γ (.eq x y) 200 := by
  rw [numeralF] at g h
  have E := (A.facts.data.basis.env.push (empty x)).push (empty y)
  have t := E.emptyEq (x:=x) (y:=y) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((t.inlineProof (extra (empty x) h)).inlineProof g) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
