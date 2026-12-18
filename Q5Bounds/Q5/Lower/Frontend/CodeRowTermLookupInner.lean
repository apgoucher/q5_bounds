import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase

/-! # Cancelling the two pairs of a selected triple

First compare the outer pairs. Their second components are codes for
the inner pairs. Move one inner record to the other code, then cancel
again. All three equalities are used jointly to rewrite the payload.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {σ : Fin 4 → Fin n}
    {U D a b c i j r s x y u v L T w z : Fin n}

open private HistoryAgreement.Graph.equalPair
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph

private theorem shiftInner (env : AddSeed.Env Γ) (a : Pf Γ (.eq v z) 524)
    (h : Pf Γ (ordered s x v) 24) : Pf Γ (ordered s x z) 850 := by
  have E := env.toEqEnv
  have self (w : Fin n) : Pf Γ (.eq w w) 529 :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have e : Order.AtRank.Agree K Γ (three s x v) (three s x z) 529 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨self s,self s⟩
    · exact ⟨self x,self x⟩
    · exact ⟨pad a (by decide),Order.AtRank.symm (by decide) E a⟩
  have c := Order.AtRank.congr E (ordered 0 1 2)
    (by rw [orderedDepth]; decide) _ _ e (by decide)
  rw [Order.renameOrdered,Order.renameOrdered,orderedDepth] at c
  exact pad (ap c h) (by decide)

private theorem inner (env : AddSeed.Env Γ) (a : Pf Γ (.eq v z) 524)
    (h : Pf Γ (ordered s x v) 24) (l : Pf Γ (ordered r y z) 48) :
    Pf Γ (andF (.eq s r) (.eq x y)) 1500 := by
  let P := ordered s x z
  let Q := ordered r y z
  have c := HistoryAgreement.Graph.equalPair (b:=s) (y:=x) (i:=r) (x:=y) (w:=z)
    ((env.push P).push Q) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((c.inlineProof (extra P l)).inlineProof (shiftInner env a h)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
