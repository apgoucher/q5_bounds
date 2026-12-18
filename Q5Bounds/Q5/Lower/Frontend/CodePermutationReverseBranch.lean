import Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep

/-! # Reversal of fixed alternatives and singleton labels -/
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

namespace Reverse
open Order.Compose (Hit Goal done)
def same (A : HF.Formula 1) (x y : Fin n) := unchanged (rename (fun _ => x) A) x y

private theorem sameDepth {A : HF.Formula 1} (h : depth A ≤ 100) (x y : Fin n) :
    depth (same A x y) ≤ 200 := by simp only [same,unchanged,depth_and,depth,depth_rename]; omega

private theorem sameReverse (E : EqEnv Γ) (A : HF.Formula 1) (s : depth A ≤ 100)
    (p : Pf Γ (same A x y) 0) : Pf Γ (same A y x) 13000 := by
  have i := p.left (Order.fits ((sameDepth s x y).trans (by decide)))
  have ai := pad i (show _ ≤ 29 by decide)
  have b := changeTwo E (same A (0:Fin 2) 1) ((sameDepth s ..).trans (by decide))
    Fin.elim0 ai (E.symm i) (e:=0)
  simp only [same,unchanged,Line.rename_and,rename,Line.rename_comp] at b
  exact pad (b p) (by decide)

theorem reverseBranch (E : EqEnv Γ) (A : HF.Formula 1) (s : depth A ≤ 100)
    (l : depth (orF P (same A x y)) ≤ 430) (r : depth (orF Q (same A y x)) ≤ 430)
    (h : Pf Γ (orF P (same A x y)) d) (a : Pf (P :: Γ) Q e) :
    Pf Γ (orF Q (same A y x)) (max d (max (e+16) 13002)+20) :=
  Decide.Graph.casesOr ⟨h,l⟩ r (Switch.left a r)
    (Switch.right (sameReverse (E.push _) A s (get List.mem_cons_self)) r)

private theorem reverseTagged (s : Pf Γ (symmetric T) 0) (l : Pf Γ (tagged T x y p q) 0) :
    Pf Γ (taggedAt T y x) 200 := by
  have a := Hit.mk l ((tagDepth ..).le.trans (by decide))
  have u : Pf Γ (reverseAt T p) 2 := (s.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have k := reverseUse u a.right.right.pf
  have g : Goal Γ (taggedAt T y x) 123 := by
    unfold taggedAt
    apply Goal.witness q
    rw [Line.rename_ex]
    apply Goal.witness p
    exact (done a.right.left.pf).leftRight ((done a.left.pf).leftRight (done k))
  exact pad (g ((tagAtDepth ..).le.trans (by decide))) (by decide)

theorem reverseLabel (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0)
    (h : Pf Γ (label T x y) 72) : Pf Γ (label T y x) 14000 := by
  let A : HF.Formula 1 := ex (doubleton 0 0 1)
  refine pad (reverseBranch (P:=taggedAt T x y) (Q:=taggedAt T y x) (x:=x) (y:=y)
    E A (of_decide_eq_true rfl) ((labelDepth T x y).le.trans (by decide))
    ((labelDepth T y x).le.trans (by decide)) h (e:=300) ?_) (by decide)
  have u : Pf (taggedAt T x y :: Γ) (taggedAt T x y) 0 := get List.mem_cons_self
  apply pad (openPair (Q:=taggedAt T y x) u (by rw [tagDepth]; decide)
    (by rw [tagAtDepth]; decide) (e:=200) ?_) (by decide)
  intro Δ i p
  exact reverseTagged (T:=T.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ)
    (p:=1) (q:=0) (carry i (extra _ s)) p
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
