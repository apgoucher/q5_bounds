import Q5Bounds.Q5.Lower.Frontend.CodeStrongBase
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

/-! # Bounded predicates used by the scan tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GuardRewrite (neg)
variable {n : Nat}

def someIn (x : Fin n) (p : HF.Formula (n+1)) :=
  ex (andF (.mem 0 x.succ) p)

def refuteAll (x : Fin n) (p : HF.Formula (n+1)) :=
  neg (.all (.imp (.mem 0 x.succ) (neg p)))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least

namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
open Strong (K get)
open GuardRewrite (Bi)
variable {n d e : Nat} {Γ : List (HF.Formula n)}

/-- Composition of membership tests within the chosen proof rank. -/
theorem chain {A B C : HF.Formula n} (sa : depth A ≤ 2^245) (sb : depth B ≤ 2^245)
    (sc : depth C ≤ 2^245) (a : Bi Γ A B K d) (b : Bi Γ B C K e) :
    Bi Γ A C K (max d e+4) := by
  have ab : price (A.imp B) ≤ K := by rw [price,depth]; unfold K; omega
  have ba : price (B.imp A) ≤ K := by rw [price,depth]; unfold K; omega
  have bc : price (B.imp C) ≤ K := by rw [price,depth]; unfold K; omega
  have cb : price (C.imp B) ≤ K := by rw [price,depth]; unfold K; omega
  apply Bi.ofProofs
  · have p := (a.push A).use (get (d:=0) List.mem_cons_self) ab
    have q := (b.push A).use p bc
    exact q.impI.enlarge (max_le le_rfl (by rw [price,depth]; unfold K; omega)) (by omega)
  · have p := (b.symm.push C).use (get (d:=0) List.mem_cons_self) cb
    have q := (a.symm.push C).use p ba
    exact q.impI.enlarge (max_le le_rfl (by rw [price,depth]; unfold K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Gate
end
