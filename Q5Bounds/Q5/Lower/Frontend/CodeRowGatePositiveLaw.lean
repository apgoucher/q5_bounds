import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositive
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropEquations

/-! # Recovering a propositional equation from a decoder branch

Use the decoder equation once in each direction. The elimination
assumption is a deduction under the view. The introduction assumption
is allowed to use the desired propositional result as a hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Strong (Pf get pad extra ap fit)
open MP (sat satDepth Move)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a σ : Fin n} {p : HF.Formula n}

theorem lawOfViewShort (G : Ground Γ U) (na : Pf Γ (number a) 512) (small : depth p ≤ 810)
    (out : Move Γ (formulaView U D a σ) p (2^226))
    (into : Pf (p :: Γ) (formulaView U D a σ) (2^232+1024)) :
    Pf Γ (law (sat U D a σ) p) (2^232+2048) := by
  let s := sat U D a σ
  have e := G.formulaEquation na D σ
  have b := formulaViewDepth U D a σ
  have c : depth s ≤ 800 := by rw [satDepth]; decide
  have r : price (DecoderLookup.iffF s (formulaView U D a σ)) ≤ Strong.K :=
    fit (by rw [DecoderLookup.iffDepth];omega)
  have t := out (by omega) (by omega)
  have l := ap (extra s t) (ap (extra s (e.left r)) (get (d:=0) List.mem_cons_self))
  have u := ap (extra p (e.right r)) into
  exact pad ((Recognize.close (c.trans (by decide)) (by omega) l).andI
    (Recognize.close (by omega) (c.trans (by decide)) u)
    (fit ((lawSize c small).trans (by decide)))) (by decide)

theorem lawOfView (G : Ground Γ U) (na : Pf Γ (number a) 512) (small : depth p ≤ 810)
    (out : Move Γ (formulaView U D a σ) p (2^226))
    (into : Pf (p :: Γ) (formulaView U D a σ) (2^232+1024)) :
    Pf Γ (law (sat U D a σ) p) (2^233) :=
  pad (lawOfViewShort G na small out into) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
