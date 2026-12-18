import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel

/-! # The condition action fixes every low label -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
variable {c L D F : Fin n}

private theorem pairOfTags (o : Pf Γ (doubleton u u p) 0)
    (k : Pf Γ (entry F u u) d) : Pf Γ (taggedAt F p p) (d+72) := by
  have g : Goal Γ (taggedAt F p p) (d+72) := by
    unfold taggedAt
    apply Goal.witness u (d:=d+60)
    rw [Line.rename_ex]
    apply Goal.witness u (d:=d+48)
    exact ((done o).leftRight ((done o).leftRight (done k))).raise (by omega)
  exact g ((tagAtDepth ..).le.trans (by decide))

private theorem atElement (a : CheckRank.Frame Γ c L) (m : Pf Γ (.mem p L) d)
    (f : Pf Γ (fixes F L) 0) (o : Pf Γ (doubleton u u p) 0) :
    Pf Γ (taggedAt F p p) (max d (2^100)+1800) := by
  have b := down a m (a.ground.equality.leftMem (pad o (by decide)))
  have t : Pf Γ ((HF.Formula.mem u L).imp (entry F u u)) 2 :=
    (f.allE u).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (pairOfTags o (ap t b)) (by omega)

/-- A singleton label {u} in L is preserved because u is in L and the
condition graph fixes u. All other labels take the unchanged branch. -/
theorem selfLabel (a : CheckRank.Frame Γ c L) (m : Pf Γ (.mem p L) d)
    (f : Pf Γ (fixes F L) 0) : Pf Γ (label F p p) (max d (2^100)+2000) := by
  let A := ex (doubleton 0 0 p.succ)
  refine shapeCases (A:=A) (x:=p) (P:=taggedAt F p p) (d:=max d (2^100)+1900)
    a.ground.equality (of_decide_eq_true rfl) ((labelDepth F p p).le.trans (by decide)) ?_
  have z : Pf (A :: Γ) A 0 := get List.mem_cons_self
  refine pad (openAt (Q:=taggedAt F p p) (e:=max d (2^100)+1800) z
    (of_decide_eq_true rfl) ((tagAtDepth ..).le.trans (by decide)) ?_) (by omega)
  intro Θ i o
  have j := comp (plusHyp Γ A) i
  exact atElement (u:=0) (F:=F.succ) (a.map j) (carry j m) (carry j f) o

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
