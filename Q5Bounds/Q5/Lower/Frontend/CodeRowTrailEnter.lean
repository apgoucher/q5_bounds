import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEncode
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeDescent
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel

/-! # From a marked native link to the search instruction

Each direct proof reads the flag in register 8. Substitution must
read register 10, and modus ponens can read 9 or 10. In every case
the selected field is equated to the child in the original path.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MatrixEval.RejectPath
open Strong (Pf pad)
open MP.Witness.Reach (Base)
variable {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M w : Fin n} {p : P}

theorem encodeDescent (a : Local p) (A : Base Γ) (t : Encoding Γ L Z X l D M w) :
    Descent Γ p L Z X l D M w (2^237) := by
  refine descent A a ?_ ?_
  · intro m Δ f j i y h k v row tags eq
    have B := A.map j
    have tree := t.tree j i h k v row.node row.nh row.nk row.nv row.shape
    have hit := t.direct j i h k v row.nv (retarget B.eq eq row.mark)
    refine pad (tree.enter a (Loaded.direct ?_ hit) (by decide)) (by decide)
    rcases tags with r | r
    · exact .inl (pad (Loaded.tagBefore B (by decide) r) (by decide))
    · exact .inr (pad (Loaded.tagBefore B (by decide) r) (by decide))
  · intro m Δ f j i y h k v row x z nx nz pair rule
    have B := A.map j
    have tree := t.tree j i h k v row.node row.nh row.nk row.nv row.shape
    have fork := t.fork j i h k v x z tree.value nx nz pair
    refine pad (tree.enter a (Loaded.nested fork.left fork.right fork.pair ?_)
      (by decide)) (by decide)
    rcases rule with ⟨tag,eq⟩ | ⟨tag,eq⟩
    · refine .inl ⟨?_,?_⟩
      · exact pad (Loaded.tagAfter (L:=f L) (Z:=f Z) (X:=f X) (l:=f l) (D:=f D)
          (M:=f M) (i:=i) (h:=h) (v:=v) (x:=x) (y:=z) B (by decide) tag) (by decide)
      rcases eq with left | right
      · exact .inl (t.left j i h k v x z nx (retarget B.eq left row.mark))
      · exact .inr (t.right j i h k v x z nz (retarget B.eq right row.mark))
    · refine .inr ⟨?_,t.right j i h k v x z nz (retarget B.eq eq row.mark)⟩
      exact pad (Loaded.tagAfter (L:=f L) (Z:=f Z) (X:=f X) (l:=f l) (D:=f D)
        (M:=f M) (i:=i) (h:=h) (v:=v) (x:=x) (y:=z) B (by decide) tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
