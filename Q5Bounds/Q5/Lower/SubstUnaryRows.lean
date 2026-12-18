import Q5Bounds.Q5.Lower.SubstClosure
import Q5Bounds.Q5.Lower.SubstUnaryClosure

/-! # One finite certificate handling all three unary rules -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open Inst (seen)

variable {M L f n k v x y : Nat}

def Good (f n k v x y : Nat) : Prop :=
  Forms n k v 0 x y ∧ (k = 31 → ArrayOf f n v)

def Miss (L f n k v x y : Nat) : Prop :=
  ∃ M, M < L ∧ ∃ l, l < L ∧ ∃ c, c < L ∧ ∃ m, m < L ∧
    0+x+y < M ∧ v < M ∧ n < M ∧
    Extra L M f (seen L l c m 2) (seen L l c m 3) (seen L l c m 4) ∧
    Closed L M n k v (seen L l c m 2) (seen L l c m 0) (seen L l c m 1) ∧
    (¬ seen L l c m 1 0 x y ∨ (k = 31 ∧ ¬ seen L l c m 4 n v 0))

theorem no_miss (g : Good f n k v x y) : ¬ Miss L f n k v x y := by
  rintro ⟨_,hl,_,_,_,_,_,_,size,hv,hn,aux,h,miss|⟨e,miss⟩⟩
  · exact miss (h.forms hl (aux.look hl hv) g.1 size)
  · exact miss (aux.array hl (g.2 e) hn hv)

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
