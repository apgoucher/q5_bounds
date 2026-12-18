import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectKey
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

/-! # Positive binary parser certificates

Insert the concrete payload and tag as the two witnesses of the parser.
No fresh numerical values are chosen. The registered MP separation test
and the region in the decoder ground supply the remaining context.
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
open DecoderArithmetic (Build done)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open private Line.rename_and Line.rename_ex Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a x y t r : Fin n}

theorem key (A : Base Γ) (G : Ground Γ U) (op : Nat) (hop : op ∈ [5,6,7,8])
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) : Key Γ U D a x y op := by
  have C : MP.Context Γ U :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),
      pad G.site.region (by decide),fun p i => A.closed p (.tail _ i)⟩
  refine ⟨C,na,nx,ny,hop,?_⟩
  rw [MP.Tag.binaryEq]
  have b : Build Γ (MP.Tag.binary op a x y) Strong.K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    refine (done inner).and ?_
    apply Build.one (d:=24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done tag).and (done outer)
  have h : op ≤ 28 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
    omega
  have sm := MP.Tag.tagSize h a.succ 0
  exact pad (b (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
