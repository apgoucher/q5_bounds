import Q5Bounds.Q5.Lower.Frontend.CodePermutationDiagonal
import Q5Bounds.Q5.Lower.Frontend.CodePermutationLabel

/-! # Components at the low level and the fixed alternative -/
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

/-- Literal transitivity for the chosen L. Convert to the level formula,
descend one member, then return to this same witness of the level. -/
theorem down (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem x L) d)
    (j : Pf Γ (.mem y x) e) : Pf Γ (.mem y L) (max (max d e) (2^100)+1600) := by
  have o := Order.Compose.ordOfReg a.reg
  have h := NameChild.down a.ground o (Order.Compose.inOfMem a.lev i) j
  exact pad (Order.Compose.memOfIn (a.ground.uniformAt o) a.lev h) (by omega)

/-- In a Kuratowski pair, both components lie in its doubleton member.
Opening that member and descending twice works at every low level. -/
theorem components (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem v L) d)
    (o : Pf Γ (ordered u p v) e) :
    Pf Γ (.mem u L) (max (max d e) (2^100)+3400) ∧
    Pf Γ (.mem p L) (max (max d e) (2^100)+3400) := by
  constructor
  · refine pad (byParts (Q:=.mem u L) (e:=max d (2^100)+3200) o
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f j r s h
    have k := a.map j
    have E := k.ground.equality
    have b := down k (carry j i) (E.rightMem h.outer)
    exact pad (down k b (E.leftMem h.both)) (by omega)
  · refine pad (byParts (Q:=.mem p L) (e:=max d (2^100)+3200) o
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f j r s h
    have k := a.map j
    have E := k.ground.equality
    have b := down k (carry j i) (E.rightMem h.outer)
    exact pad (down k b (E.rightMem h.both)) (by omega)

/-- For a self-match, the negative shape test gives the fallback
alternative by reflexivity. The caller provides only the positive case. -/
theorem shapeCases {A : HF.Formula n} (E : EqEnv Γ)
    (s : depth A ≤ 200) (r : depth (orF P (unchanged A x x)) ≤ 430)
    (a : Pf (A :: Γ) P d) : Pf Γ (orF P (unchanged A x x)) (d+100) := by
  have w : depth (orF A (Force.N A)) ≤ 430 := by
    simp only [Switch.orDepth,depth]; omega
  have h : Pf Γ (orF A (Force.N A)) 2 :=
    (get (d:=0) (Γ:=Force.N A :: Γ) List.mem_cons_self).impI.enlarge
      (max_le le_rfl (Order.fits w)) le_rfl
  have k : depth (unchanged A x x) ≤ 430 := by rw [Switch.orDepth] at r; omega
  have l : Pf (Force.N A :: Γ) (unchanged A x x) 26 :=
    ((E.push (Force.N A)).refl x).andI (get (d:=0) List.mem_cons_self) (Order.fits k)
  exact pad (Graph.casesOr (A:=A) (B:=Force.N A) (Hit.mk h w) r
    (Switch.left a r) (Switch.right l r)) (by omega)

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
