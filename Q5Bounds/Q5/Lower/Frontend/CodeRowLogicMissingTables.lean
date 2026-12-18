import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableStationary

/-! # Instantiating the decoder on an arbitrary denied substitution

First select a radius, then the capacity for all addresses in that
radius. The product and its successor determine the table code before
the search is invoked. No value depends on the later search bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

theorem tables (checks : Checks) : Alignment.Countertables additional := by
  apply prior
  intro n Γ f e paid k x a b z q stationary nx na nb nz ez denied run
  let P := number a
  let Q := number b
  have j : Force.extend id Γ (Q::P::Γ) := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have A := lookupBase.map (Force.comp e j)
  have p : AddSeed.Pf (Q :: P :: Γ) P 512 := AddSeed.get (.tail _ List.mem_cons_self)
  have v : AddSeed.Pf (Q :: P :: Γ) Q 512 := AddSeed.get List.mem_cons_self
  have z₀ := Strong.carry j nz
  have z₁ := Strong.carry j ez
  rw [renameId] at z₀ z₁
  have zz : AddSeed.Pf (Q :: P :: Γ) (numeralF z 0) 24 := by
    rw [numeralF]
    exact z₁.arithmetic
  suffices h : Pf (Q :: P :: Γ) .bot (transferCost - 2^224+59000) by
    exact pad ((h.inlineProof (extra P nb)).inlineProof na) (by decide)
  refine pad (withSpan (d:=transferCost - 2^224+48000) A z₀.arithmetic zz p v ?_) (by decide)
  intro m Δ g i r u w nr span
  have step := Force.comp j i
  have ctx := Force.comp e step
  refine pad (withLength (d:=transferCost - 2^224+36000) ctx nr ?_) (by decide)
  intro k₀ Θ l j₀ len nl capacity
  have tr := Force.comp step j₀
  have scp := Force.comp e tr
  refine pad (build (insert:=(k == 1)) (q:=.bot) (d:=transferCost - 2^224)
    (lookupBase.map scp) (decoderGround.map scp) (paid.map tr) (num j₀ nr) nl
    (l (g (f (site 4)))) (l (g (f (site 3)))) (l (g x)) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro k₁ Φ h j₁ s M y c packet nm ny nc succ table
  have total := Force.comp tr j₁
  have sp := (span.map j₀).map j₁
  have no := Strong.carry total denied
  rw [rename,rowMap,rename] at no
  have finalCtx := Force.comp e total
  have nx' := MP.numMap total nx
  have record : Record Φ k (h ∘ l ∘ g ∘ f) (h (l (g x))) (h (l (g z)))
      (h (l (g a))) (h (l (g b))) (h (l r)) (h len) c M y :=
    ⟨finalCtx,paid.map total,q.large,nx',stationary.map total,
      capacity.map j₁,⟨h (l u),h (l w),sp⟩,num j₁ nl,nm,ny,nc,succ,table,no⟩
  exact run total s packet.index (record.missing checks packet)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
