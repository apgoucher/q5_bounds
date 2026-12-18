import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitKey
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSentence

/-! # Emitting the Separation and Collection axiom rows

Read an agreement at depth zero. The sentence code is built from the same
two registers used to read the body. The semantic proof is applied at the
actual code in the extended context before testing the output bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction Row Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {x y t z i h w p q a b L r R l M c v : Fin n} {k : Bool}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

namespace Emit

def test (k : Bool) : MatrixEval.P := .imp (antecedent k) (writeAxiom (outline k))

theorem emit (sem : Semantic G Λ k)
    (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (nx : AddSeed.Pf Γ (number x) 0)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (s : Stamp Γ k x y i h w t z)
    (ny : AddSeed.Pf Γ (number y) 0) (zero : AddSeed.Pf Γ (numeralF y 0) 0)
    (na : AddSeed.Pf Γ (number a) 0) (one : AddSeed.Pf Γ (numeralF a 1) 0)
    (nb : AddSeed.Pf Γ (number b) 0) (rd : Probe.Logic.Read Γ p q p q (wrapped k) b)
    (tree : Tree Γ st.slots ρ st.reg (outline k) b 16) :
    Fits Γ (st.view ρ (test k)) (2^239+2^230) := by
  refine (read (d:=2^239+2^229) (goal:=writeAxiom (outline k)) run s zero
    pos rx ry np nq ?_).pad (by decide)
  intro Θ e child
  have u := sem (run.book.map e) ((num e ny).enlarge (by decide) le_rfl)
    ((labelMap e zero).enlarge (by decide) le_rfl)
    ((num e np).enlarge (by decide) le_rfl) ((num e nq).enlarge (by decide) le_rfl)
    ((num e nb).enlarge (by decide) le_rfl) (rd.map e) child
  exact (run.map e).sentence (.reg (pos.map id) (AddSeed.pad (num e nx) (by decide)))
    (num e na) (labelMap e one) (num e ny) (labelMap e zero)
    (tree.map e) (avoidsOutline k) u

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
