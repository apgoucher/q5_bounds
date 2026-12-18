import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutput

/-! # Reading address expressions through nested graph binders -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Calc.operationProof Calc.recover from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
open private Calc.openArith from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertArith

private theorem both (A : Base Γ) (h : Pf Γ (Output s f ρ (.bin .pair α β) z) 0)
    (sm : depth (Output s f ρ (.bin .pair α β) z) ≤ 2^245)
    (body : Calc.BothOperands Γ s f ρ z α β (@pairF) d) : Pf Γ .bot (d+2^226) := by
  refine Calc.openArith .pair (@pairF) (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=α) (b:=β) ?_
    A h sm body
  intro m Δ A x y z g nx ny op
  exact Calc.recover A nx ny (Calc.operationProof s x y z g op)

private theorem identify (A : Base Γ) (u : Pf Γ (pairF x y z) d)
    (v : Pf Γ (pairF x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := pairF x y z
  let Q := pairF x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := MP.Witness.Reach.Pure.pairSame (x:=x) (y:=y) (z:=z) (w:=w)
    (A.map a) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact (t.inlineProof (extra P v)).inlineProof u

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.pair (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (pairF x y z) 24) :
    Known Γ s f ρ (.bin .pair α β) z (max d e + 2^227) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300025+2^226) := by
    refine both (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_pair] at t'
    have E : Pf Θ (.eq (l w) (l (g z))) (max d e + 2^220 + 300024) := identify (A.map ext) (Calc.shiftPair (A.map ext) pair X Y) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

private theorem sameNext (A : Base Γ) (p : Pf Γ (successor x z) 0)
    (q : Pf Γ (successor y v) 24) (e : Pf Γ (.eq x y) d) :
    Pf Γ (.eq z v) (d+1464) := by
  let P := HF.Formula.eq x y
  let Q := successor y v
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have b := (A.map a).facts.data.basis.env
  have r := Unpair.shiftSucc b (AddSeed.get (p:=P) (.tail _ List.mem_cons_self))
    (AddSeed.extra Q (AddSeed.extra P p.arithmetic))
  let S := successor y z
  have g := AddAdvance.sameSucc (x:=y) (a:=z) (b:=v) (b.push S)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have h := (g.inlineProof r).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact (h.inlineProof (extra P q)).inlineProof e

theorem Known.next (a : Known Γ s f ρ α x d) (p : Pf Γ (successor x y) 24) :
    Known Γ s f ρ (.bin .add α (.lit 1)) y (d+2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g y)).imp .bot
  have bad : Pf (N :: Δ) .bot (d+1465+2^227) := by
    refine Calc.openSucc (a:=α) (s:=u) (f:=v) (ρ:=τ) (z:=w)
      (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' step L sl
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have P : Pf Θ (successor (l (g x)) (l (g y))) 24 := carry i p
    have E := sameNext (A.map ext) step P X
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact ap no E
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
