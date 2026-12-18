import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputPair
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBase

/-! # Keeping the exact charge for a register increment under two pairs -/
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

open private sameNext from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputPair

private def shiftExtend {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.tightNext (a : Known Γ s f ρ α x d) (p : Pf Γ (successor x y) 24) :
    Known Γ s f ρ (.bin .add α (.lit 1)) y (d+1465+2^227+10) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g y)).imp .bot
  have bad : Pf (N :: Δ) .bot (d+1465+2^227) := by
    refine Calc.openSucc (a:=α) (s:=u) (f:=v) (ρ:=τ) (z:=w)
      (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' step L sl
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (shiftExtend (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have P : Pf Θ (successor (l (g x)) (l (g y))) 24 := carry i p
    have E := sameNext (A.map ext) step P X
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact ap no E
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

def nextKey (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (MatrixEval.Table.plus (.var 16) (.lit 1)) : E)

theorem Stamp.nextKnown (p : Stamp Γ k x u i h w t z) (step : AddSeed.Pf Γ (successor y u) 0)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Known Γ st.slots ρ st.reg (nextKey k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (p.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg r₁) (Known.tightNext (Known.reg r₂) (step.enlarge (by decide) (by decide))) (p.inner.enlarge (by decide) (by decide)))
    (p.outer.enlarge (by decide) (by decide))) (by decide)

theorem Stamp.nextInput (p : Stamp Γ k x u i h w t z) (step : AddSeed.Pf Γ (successor y u) 0)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Input Γ st ρ (nextKey k) t := by
  refine ⟨AddSeed.pad p.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨(p.map e).nextKnown (DecoderArithmetic.Values.succMap e step) (r₁.map g) (r₂.map g),?_⟩
  intro b Ξ k j q
  exact ((p.map e).map j).nextKnown (DecoderArithmetic.Values.succMap j (DecoderArithmetic.Values.succMap e step)) (((r₁.map g).map k).push q (by decide))
    (((r₂.map g).map k).push q (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
