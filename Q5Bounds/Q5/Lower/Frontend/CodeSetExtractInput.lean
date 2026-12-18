import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic
import Q5Bounds.Q5.Lower.Frontend.CodeSetExtractDepth

/-! # Introducing the actual input name and the original condition -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three_map)
open GraphKit (depth depth_ex depth_rename depth_and)
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_and
  CodeInduction.Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n r k d : Nat}

private theorem witness {p : HF.Formula (n+1)} {Γ : List (HF.Formula r)}
    (σ : Fin n → Fin r) (i : Fin r)
    (a : Deriv Γ (rename (Fin.cases i σ) p) k d) (h : price (ex p) ≤ k) :
    Deriv Γ (rename σ (ex p)) k (d+12) := by
  rw [CodeInduction.Line.rename_ex]
  apply Deriv.exI i
  · rw [CodeInduction.Line.rename_comp,
      show atSlot i ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases i σ
        from funext (Fin.cases rfl fun _ => rfl)]
    exact a
  · simpa only [price,depth_ex,depth_rename] using h

variable {Δ : List (HF.Formula 12)}

private theorem assemble {a b c f : HF.Formula 12}
    (da : Deriv Δ a 0 0) (db : Deriv Δ b (2^256) 48)
    (dc : Deriv Δ c (2^256) 72) (df : Deriv Δ f 0 0)
    (room : depth (andF a (andF b (andF c f))) ≤ 2^253) :
    Deriv Δ (andF a (andF b (andF c f))) (2^256) 144 := by
  simp only [depth_and] at room
  have s := dc.andI (df.enlarge (Nat.zero_le _) le_rfl)
    (by simp only [price,depth_and]; omega)
  have t := db.andI s (by simp only [price,depth_and]; omega)
  exact (da.enlarge (Nat.zero_le _) le_rfl).andI t (by simp only [price,depth_and]; omega)

private theorem mapMem (σ : Fin n → Fin r) (i j : Fin n) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

end Q5Bounds.Frontend.SetProof.Search
