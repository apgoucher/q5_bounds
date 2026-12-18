import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticIntro
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverse

/-! # Absoluteness of the arithmetic operations at the numerical scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (three)
open Strong (Pf K get extra)
open GraphKit (depth)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)

namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z : Fin n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem atThree (mul : Bool) (x y z U : Fin n) :
    rel (op mul 0 1 2) U (three x y z) = rel (op mul x y z) U id := by
  have h := relPre (three x y z) U id (op mul 0 1 2)
  rw [opMap] at h
  exact h.symm

theorem absolute (B : Tag.Supplied Γ G s Λ)
    (fees : ∀ m, RawSeparate.sepF (clause m) ∈ Λ) (mul : Bool)
    (lx : Pf Γ (.mem x (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (lz : Pf Γ (.mem z (s 2)) 0) :
    Bi Γ (rel (op mul 0 1 2) (s 2) (three x y z)) (op mul x y z) K (2^235+10) := by
  rw [atThree]
  have h := opSmall mul x y z
  have t := relSize (op mul x y z) (s 2)
  apply Bi.ofProofs
  · let T := rel (op mul x y z) (s 2) id
    have v : Pf (T::Γ) (op mul x y z) (2^235) := readOp (B.map (Force.addContext Γ T)) mul (extra T lx)
      (extra T ly) (extra T lz) (get List.mem_cons_self)
    exact v.impI.enlarge (by simp only [price,K,T,depth];omega) (by decide)
  · let T := op mul x y z
    have v : Pf (T::Γ) (rel T (s 2) id) 139000 := writeOp (x:=x) (y:=y) (z:=z) (B.map (Force.addContext Γ T))
      fees mul (get List.mem_cons_self)
    exact v.impI.enlarge (by simp only [price,K,T,depth];omega) (by decide)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

