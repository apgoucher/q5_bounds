import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceKeep

/-! # Substitution at the new step

Specialize the structural congruence proof in CodeOrderTransport to
arithmetic rank and formulas of depth at most 1024. The final choice
rule keeps enough room for all three step witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {m f : Nat}

def Agree (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, Pf Γ (.eq (ρ i) (τ i)) d ∧ Pf Γ (.eq (τ i) (ρ i)) d

theorem congrFull (a : Env Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  Order.AtRank.congr a.toEqEnv P (by unfold K cap; omega) ρ τ h pos

theorem choose (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 128) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,cap]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.AddAdvance
end
