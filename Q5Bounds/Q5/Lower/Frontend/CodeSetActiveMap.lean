import Q5Bounds.Q5.Lower.Frontend.CodeSetBase

/-! # Changing the final condition in a tag without changing either witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

namespace Tag
variable {a b c : HF.Formula n}

theorem underAnd (a : HF.Formula n) (f : Prepare.MapProof Γ b c K d) :
    Prepare.MapProof Γ (andF a b) (andF a c) K (d+52) := by
  intro hab hac
  have small (u v : HF.Formula n) (h : price (andF u v) + 64 ≤ K) :
      price v + 64 ≤ K := by
    rw [price,depth_and] at h
    unfold price
    omega
  have bc := (f (small _ _ hab) (small _ _ hac)).impI
  have hi : price (b.imp c) ≤ K := by
    simp only [price,depth_and,depth] at hab hac ⊢
    omega
  have src : Pf (andF a b :: Γ) (andF a b) 0 := get List.mem_cons_self
  have u : price (andF a b) ≤ K := by omega
  have rhs := (bc.weaken (Θ:=andF a b :: Γ) (fun _ i => .tail _ i)).mp (src.right u)
  exact ((src.left u).andI (rhs.enlarge (by omega : _ ≤ K) le_rfl) (by omega)).enlarge
    le_rfl (by omega)

theorem underOr (a : HF.Formula n) (f : Prepare.MapProof Γ b c K d) :
    Prepare.MapProof Γ (orF a b) (orF a c) K (d+6) := by
  intro hab hac
  have small (u v : HF.Formula n) (h : price (orF u v) + 64 ≤ K) :
      price v + 64 ≤ K := by
    rw [price,orF,depth] at h
    unfold price
    omega
  have bc := (f (small _ _ hab) (small _ _ hac)).impI
  have hi : price (b.imp c) ≤ K := by
    simp only [price,orF,depth] at hab hac ⊢
    omega
  let Δ := (a.imp .bot) :: (orF a b) :: Γ
  have src : Pf Δ ((a.imp .bot).imp b) 0 := get (.tail _ List.mem_cons_self)
  have arg : Pf Δ (a.imp .bot) 0 := get List.mem_cons_self
  have h := (bc.weaken (Θ:=Δ) (fun _ i => .tail _ (.tail _ i))).mp (src.mp arg)
  have cap : price (orF a c) ≤ K := by omega
  change price ((a.imp .bot).imp c) ≤ K at cap
  exact h.impI.enlarge (by omega) (by omega)

end Tag

end Q5Bounds.Frontend.SetProof.Force
end
