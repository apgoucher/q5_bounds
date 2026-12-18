import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective

/-! # The two child codes and one binary parser judgment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t s z : Fin n}

structure Key (Γ : List (HF.Formula n)) (U D c b a : Fin n) (k : Nat) : Prop where
  ctx : MP.Context Γ U
  top : Pf Γ (number c) 512
  left : Pf Γ (number b) 512
  right : Pf Γ (number a) 512
  op : k ∈ [5,6,7,8]
  parse : Pf Γ (rename (Decoder.four D c b a) (binaryF k)) 96

theorem Key.map (A : Key Γ U D c b a k) (w : Force.extend f Γ Δ) :
    Key Δ (f U) (f D) (f c) (f b) (f a) k := by
  have h := carry w A.parse
  rw [Line.rename_comp,Decoder.four_map] at h
  exact ⟨A.ctx.map w,MP.numMap w A.top,MP.numMap w A.left,MP.numMap w A.right,A.op,h⟩

theorem Key.fresh (A : Key Γ U D c b a k) :
    Key (Γ.map (rename Fin.succ)) U.succ D.succ c.succ b.succ a.succ k :=
  A.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
