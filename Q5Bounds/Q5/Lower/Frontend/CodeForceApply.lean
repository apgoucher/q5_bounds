import Q5Bounds.Q5.Lower.Frontend.CodeForceRead
import Q5Bounds.Q5.Lower.Frontend.CodeForceVerify
import Q5Bounds.Q5.Lower.Frontend.CodeScreenedCheck

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)

open Line.Ground (atNames readout)
open GraphKit (depth depth_rename)

def attached (links : Form Env) := (atNames readout η).conj links

def returned (links : Form Env) :=
  atNames Line.Ground.positive η :: given Line.acceptable (laws (attached links))

private theorem small {φ : HF.Formula 8} (h : depth φ ≤ 2^250+1) :
    formulaRank (atNames φ η) + 2 ≤ 2^256 := by
  apply le_trans (Nat.add_le_add_right (Line.Ground.forceRank φ η) 2)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 h) _) _)
  decide

theorem price_readout : formulaRank (atNames readout η) + 2 ≤ 2^256 := by
  apply small
  have a : depth Line.satF ≤ 800 := by decide +kernel
  rw [readout,depth,Line.Ground.response,Line.Ground.positive,depth_rename,depth_rename]
  have cap (x y : Nat) (h : x ≤ 800) (l : y ≤ 2^250) : max x y + 1 ≤ 2^250+1 :=
    Nat.add_le_add_right (max_le (h.trans (by decide)) l) 1
  exact cap _ _ a Line.check_depth

private theorem spend {F : Ctx} {p q : Form F} {Γ : Assumptions F} {k : Nat}
    (base : 520 ≤ k) (rp : formulaRank p + 2 ≤ k) (rq : formulaRank q ≤ 28)
    (got : Deduction Γ p k 10) (take : Deduction (p :: Γ) q k (k-2)) :
    Deduction Γ q k k := by
  apply (got.cut take).enlarge
  · rw [formulaRank]; omega
  · omega

private theorem pairCap {p q : Form Env} {k : Nat} (a : formulaRank p + 2 ≤ k)
    (b : formulaRank q + 2 ≤ k) : formulaRank (p.conj q) + 2 ≤ k := by
  rw [formulaRank]
  omega

private theorem price_attached {links : Form Env} (h : formulaRank links + 2 ≤ 2^256) :
    formulaRank (attached links) + 2 ≤ 2^256 :=
  pairCap price_readout h

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
