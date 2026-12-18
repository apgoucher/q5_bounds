import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiplePayload

/-! # A common multiple from the inductive set available before parsing

The set witnessing infinity may have non-numerical members. Separate
the numerical indices that already have a common multiple, so the
successor step has the arithmetic guard it needs. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

def state (i : Fin n) := andF (number i) (existsCommon i)

def test := Values.test (state 0) (1 : Fin 5) 0

theorem testDepth : depth test ≤ 210 := by
  rw [test,Values.test,depth_rename]
  decide +kernel

private theorem stateDepth (i : Fin n) : depth (state i) ≤ 1000 := by
  have a := existsCommon.size i
  rw [state,depth_and,AddAdvance.numDepth]
  omega

private theorem testAt (x i : Fin n) : Values.test (state 0) x i = state i := by
  rw [Values.test,state,Line.rename_and,Line.rename_number,existsCommon.map]
  rfl

private theorem advance (A : Base Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (state i) 51) : Pf Γ (state j) (2^229) := by
  let H := number j
  let E := existsCommon i
  let t := Force.comp (Force.addContext Γ H) (Force.addContext (H::Γ) E)
  have ni := pad (h.left (fit ((stateDepth ..).trans (by decide)))) (by decide : 51+24 ≤ 512)
  have nj := AddAdvance.isSuccNumber A.facts.data.basis.env ni s
  have old := h.right (fit ((stateDepth ..).trans (by decide)))
  have new := existsCommon.next (i:=i) (j:=j) (A.map t) (extra E (extra H ni))
    (get (.tail _ List.mem_cons_self)) (extra E (extra H s)) (get List.mem_cons_self)
  have out := (new.inlineProof (extra H old)).inlineProof nj
  exact pad (nj.andI out (fit ((stateDepth j).trans (by decide)))) (by decide)

theorem multiple (A : Base Γ) (paid : Order.closed n (RawSeparate.sepF test) ∈ Γ)
    (nl : Pf Γ (number l) 512) : Pf Γ (existsCommon l) (2^230) := by
  have a : Values.Cases Γ (state 0) l (2^229) := by
    refine ⟨stateDepth _,?_,?_⟩
    · intro m Δ g e i z
      rw [testAt]
      have ni := pad (Commutative.emptyNumber (A.map e).facts.data.basis.env z)
        (by decide : 184 ≤ 512)
      exact pad (ni.andI (existsCommon.start (A.map e) z ni)
        (fit ((stateDepth i).trans (by decide)))) (by decide)
    intro m Δ g e i j s h
    rw [testAt] at h ⊢
    exact advance (A.map e) s h
  have h := a.induct A.facts.data.seed paid nl
  rw [testAt] at h
  exact pad (h.right (fit ((stateDepth l).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
