import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

/-! # Preserving a variable answer under a stack extension

The child's table provides the old index and its value. One row for
the successor index suffices, regardless of the new head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private tailBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofTail

theorem tailHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (plus i o j) 0)
    (old : Pf Γ (pairF z i x) 0) (new : Pf Γ (pairF z j y) 0)
    (stack : Pf Γ (pairF h a b) 0)
    (ny : Pf Γ (number y) 0) (nb : Pf Γ (number b) 0) (nu : Pf Γ (number u) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 x a u) d) :
    Pf Γ (CanHit (combined Rest.rest) 0 y b u) (d+2^237+300) := by
  let L := (CanHit (combined Rest.rest) 0 y b u).imp .bot
  let r := Force.addContext Γ L
  have fail : Pf (L::Γ) .bot (d+(36+2^237+1)+200) := by
    refine withHit (d:=36+2^237+1) (by decide : 0 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have J := Force.comp r e
    let ρ : Fin 11 → Fin m := Fin.cases (f u) (Fin.cases (f b) (Fin.cases (f a) (Fin.cases (f h)
      (Fin.cases (f x) (Fin.cases (f y) (Fin.cases (f j) (Fin.cases (f i) (three (f o) (f z) W))))))))
    have input : Policy.Input .tail Δ ρ := by
      change Policy.assumptions Δ ρ 6 tailBody
      simp only [tailBody,Policy.assumptions,Line.rename_num,Line.rename_pair,Line.rename_plus]
      have step' := carry J step
      rw [Line.rename_plus] at step'
      have hz := mapLit J zero
      have ho := mapLit J one
      have cn := mapPair J new
      have co := mapPair J old
      have st := mapPair J stack
      exact ⟨hz,ho,step',cn,co,st,trivial⟩
    have answer : Pf Δ (rename ρ Policy.tail.result) 36 := by
      change Pf Δ (rename ρ (entryF 0 10 4 2 0)) 36
      rw [entryMap]
      exact row
    have out := input.hit (B.map J) reg.union add (W:=W) rfl (Row.MP.numMap J ny).arithmetic
      (Row.MP.numMap J nb).arithmetic (Row.MP.numMap J nu).arithmetic fw ok answer
    have deny := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) y b u
  apply fail.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
