import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch
import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise

/-! # Specialising unary background principles to physical verifier slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing (Decoder)
open GraphKit (depth depth_rename)
open SetArithmetic (rename three)

variable {n r k d : Nat} {Δ : List (HF.Formula r)}

private theorem bindAt {σ : Fin n → Fin r} {p : HF.Formula (n+1)}
    (a : Deriv Δ (rename σ (.all p)) k d) (i : Fin r) :
    Deriv Δ (rename (Fin.cases i σ) p) (max k (price (.all p))) (d+2) :=
  (a.enlarge (le_max_left ..) le_rfl).specialise i (le_max_right ..)

def fiveSlots : Fin 6 → Fin 12 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (fun _ => Fin.last 11)))))

def orderSlots : Fin 4 → Fin 12 :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (fun _ => Fin.last 11)))

variable {Ω : List (HF.Formula 1)}

private theorem fromRaised {p : HF.Formula 1} (h : p ∈ Ω) :
    Deriv (returning ++ raised Ω) (last p) 0 0 :=
  .hyp (List.mem_append.mpr (.inr (List.mem_map_of_mem h)))

theorem fiveAt {p : HF.Formula 6} (h : HF.Formula.all (.all (.all (.all (.all p)))) ∈ Ω)
    (small : depth p ≤ 2^253) :
    Deriv (returning ++ raised Ω) (rename fiveSlots p) (2^256) 10 := by
  have a := fromRaised h
  unfold last at a
  apply (bindAt (bindAt (bindAt (bindAt (bindAt a 4) 3) 2) 1) 0).enlarge
  · simp only [price,depth]
    omega
  · exact le_rfl

theorem threeAt {p : HF.Formula 4} (h : HF.Formula.all (.all (.all p)) ∈ Ω)
    (small : depth p ≤ 2^253) :
    Deriv (returning ++ raised Ω) (rename orderSlots p) (2^256) 6 := by
  have a := fromRaised h
  unfold last at a
  apply (bindAt (bindAt (bindAt a 3) 2) 1).enlarge
  · simp only [price,depth]
    omega
  · exact le_rfl

end Q5Bounds.Frontend.SetProof.Search
