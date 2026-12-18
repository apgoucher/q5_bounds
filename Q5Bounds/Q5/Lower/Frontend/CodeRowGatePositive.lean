import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveBelow
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll

/-! # Introducing the four binary branches of the decoder

The same two children witness the two existential binders in each
branch. Their strict bounds and the parser certificate do not depend
on the assignment. Only the last disjunction choice depends on the tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad fit)
open MP (sat satDepth satMap)
open Propositional (combine combineDepth)
open DecoderArithmetic (Build done)
open HistoryAgreement.Graph (formulaView formulaViewDepth)
open private Rejection.guarded Rejection.skip Rejection.select
  from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m op d : Nat} {Γ : List (HF.Formula n)} {U D a x y σ : Fin n}

private def node (op : Nat) (U D a σ x y : Fin n) :=
  andF (andF (.mem x a) (andF (.mem y a) (rename (Decoder.four D a x y) (binaryF op))))
    (combine op (sat U D x σ) (sat U D y σ))

private theorem nodeMap (f : Fin n → Fin m) (op : Nat) (U D a σ x y : Fin n) :
    rename f (node op U D a σ x y) = node op (f U) (f D) (f a) (f σ) (f x) (f y) := by
  simp only [node,Line.rename_and,Line.rename_comp,Decoder.four_map,combineMap,satMap]
  rfl

private def binaryCase (op : Nat) (U D a σ : Fin n) :=
  ex (ex (node op U.succ.succ D.succ.succ a.succ.succ σ.succ.succ 1 0))

private theorem nodeSize (hop : op ≤ 28) (U D a σ x y : Fin n) :
    depth (node op U D a σ x y) ≤ 1000 := by
  have t := MP.Tag.tagSize hop a.succ 0
  have b := combineDepth (p:=sat U D x σ) (q:=sat U D y σ) op
    (by rw [satDepth]; decide) (by rw [satDepth]; decide)
  simp only [node,depth_and,MP.Tag.binaryEq,MP.Tag.binary,depth_ex,MP.Tag.size,depth]
  omega

private theorem introduce (K : Key Γ U D a x y op)
    (s : Pf Γ (combine op (sat U D x σ) (sat U D y σ)) d) :
    Pf Γ (binaryCase op U D a σ) (max d (2^232)+100) := by
  obtain ⟨l,r⟩ := K.below
  have w : Build Γ (binaryCase op U D a σ) Strong.K
      (max (max (2^228) (max (2^228) 96+24)+24) d+24+12+12) := by
    unfold binaryCase
    apply Build.one x
    rw [Line.rename_ex,nodeMap]
    apply Build.one y
    rw [nodeMap]
    exact ((done l).and ((done r).and (done K.parse))).and (done s)
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have b := nodeSize (op:=op) (by omega) U.succ.succ D.succ.succ a.succ.succ σ.succ.succ 1 0
  exact pad (w (fit (by rw [binaryCase,depth_ex,depth_ex];omega))) (by omega)

theorem positive (K : Key Γ U D a x y op) (live : Pf Γ (.mem σ U) 8192)
    (s : Pf Γ (combine op (sat U D x σ) (sat U D y σ)) d) :
    Pf Γ (formulaView U D a σ) (max d (2^232)+1024) := by
  have u := introduce K s
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+48) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.select u))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+64) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.select u)))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+80) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip (Rejection.select u))))
  · refine pad (Rejection.guarded (d:=max d (2^232)+100+96) live ?_
      (formulaViewDepth U D a σ)) (by omega)
    exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip
      (Rejection.skip (Rejection.select u)))))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
