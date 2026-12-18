import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseBranch

/-! # A symmetric condition graph gives a symmetric name graph -/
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

private abbrev positive (G T x y : Fin n) :=
  ex (ex (ex (ex (nameMatch (up4 G) (up4 T) (up4 x) (up4 y) 3 2 1 0))))

private theorem positiveDepth (G T x y : Fin n) : depth (positive G T x y) = 59 := by
  simp only [positive,depth_ex,depNameMatch]

private theorem switchPositive (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0)
    (L : Pf Γ (layer 4 G x) 1024)
    (l : Pf Γ (nameMatch G T x y u p a b) 0) :
    Pf Γ (positive G T y x) 14120 := by
  have h := Hit.mk l ((depNameMatch ..).le.trans (by decide))
  have r := (descendParts (a:=2) (d:=0) (by decide) E L (pad h.left.pf (by decide))).1
  have k := reverseUse (takeReverse (i:=1) (by decide) r) h.right.right.left.pf
  have t := reverseLabel E s h.right.right.right.pf
  have g : Goal Γ (positive G T y x) 14120 := by
    unfold positive
    apply Goal.witness a
    rw [Line.rename_ex]
    apply Goal.witness b
    rw [Line.rename_ex,Line.rename_ex]
    apply Goal.witness u
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    apply Goal.witness p
    exact (done h.right.left.pf).leftRight ((done h.left.pf).leftRight
      ((done k).leftRight (done t)))
  exact g ((positiveDepth ..).le.trans (by decide))

/-- The recursive name component uses only the hypothesis at a strict
descendant. The label uses symmetry of the previously chosen graph. -/
theorem nameCase (E : EqEnv Γ) (s : Pf Γ (symmetric T) 0) : Member Γ .name G T := by
  intro m Δ f i x y L h
  let A : HF.Formula 1 := ex (ex (ordered 1 0 2))
  let P := positive (f G) (f T) x y
  let Q := positive (f G) (f T) y x
  refine pad (reverseBranch (P:=P) (Q:=Q) (x:=x) (y:=y) (E.map i) A
    (of_decide_eq_true rfl) ((depMember .name (f G) (f T) x y).trans (by decide))
    ((depMember .name (f G) (f T) y x).trans (by decide)) h (e:=14312) ?_) (by decide)
  have l : Pf (P :: Δ) P 0 := get List.mem_cons_self
  refine openFour (Q:=Q) l (e:=14120) (by rw [depNameMatch]; decide)
    (by unfold Q; rw [positiveDepth]; decide) ?_
  intro Θ j p
  have k := comp (plusHyp Δ P) j
  have ld := carry k L
  rw [renLayer] at ld
  exact switchPositive (E.map (comp i k)) (T:=up4 (f T)) (carry (comp i k) s) ld
    (y:=up4 y) (u:=3) (p:=2) (a:=1) (b:=0) p

/-- Cutting the condition graph's symmetry proof into the deduction
keeps its height out of the recursive induction step. -/
theorem nameGraph (E : EqEnv Γ) (h : Pf Γ (graph .name G M T) 0)
    (law : Order.closed n reverseAx ∈ Γ)
    (a : Decide.CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) (s : Pf Γ (symmetric T) d) :
    Pf Γ (symmetric G) (max d (2^220+83)+3) := by
  have i := plusHyp Γ (symmetric T)
  exact cite s (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (symmetricIf (E.map i) (extra _ h) (nameCase (E.map i) (get List.mem_cons_self))
      (.tail _ law) (a.map i) (.tail _ pair) (extra _ e))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
