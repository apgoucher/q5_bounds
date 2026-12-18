import Q5Bounds.Q5.Lower.Frontend.CodeSetActiveMap

/-! # Transitivity on a singleton condition tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

namespace Tag

abbrev attached (w : Site n) (q x : Fin n) :=
  andF (valid w x) (Certificate.belowF q x w.carrier w.order)

theorem changeTag (o : Preorder Γ w) (v : Pf Γ (valid w r) 512)
    (link : Pf Γ (edge w r q) (2^239)) (x : Fin n) :
    Prepare.MapProof Γ (attached w q x) (attached w r x) K (2^239+100) := by
  intro a b
  let Δ := attached w q x :: Γ
  have ab : Pf Δ (attached w q x) 0 := get List.mem_cons_self
  have room : price (attached w q x) ≤ K := by omega
  have small : price (andF (valid w q) (edge w q x)) ≤ K := by
    rw [attached,price,depth_and] at a
    change price (Certificate.belowF q x w.carrier w.order) ≤ K
    unfold price
    omega
  have small' : price (andF (valid w r) (edge w r x)) ≤ K := by
    rw [attached,price,depth_and] at b
    change price (Certificate.belowF r x w.carrier w.order) ≤ K
    unfold price
    omega
  have vx := ab.left room
  have h : Pf Δ (andF (valid w q) (edge w q x)) 24 := ab.right room
  have vr := v.weaken (Θ:=Δ) fun _ i => .tail _ i
  have t := (o.trans x q r).weaken (Θ:=Δ) fun _ i => .tail _ i
  have u := link.weaken (Θ:=Δ) fun _ i => .tail _ i
  have out := ap (ap (ap (ap (ap t vx) (h.left small)) vr) u) (h.right small)
  have final := vr.andI out small'
  have cap : price (attached w r x) ≤ K := by omega
  exact (vx.andI final cap).enlarge le_rfl (by decide)

end Tag

end Q5Bounds.Frontend.SetProof.Force
end
