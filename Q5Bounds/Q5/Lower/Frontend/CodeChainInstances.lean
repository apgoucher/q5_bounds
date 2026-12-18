import Q5Bounds.Q5.Lower.Frontend.CodeChainInduction
import Q5Bounds.Q5.Lower.Frontend.CodeFoundation
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationTransFinish

/-! # The two atomic predicates and the predicate for verification -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open AtomicInduction
open SetProof.Order (EqEnv)
variable {Θ : List (HF.Formula r)} {s : Site r}

def atomic (A : Predicate) (s : Site r) := A.test (s.map Fin.succ) 0

theorem atomicPrinciple (A : Predicate) (s : Site r) :
    principle s (atomic A s) = instanceFor A s := by
  unfold principle activeProgress children eval atomic
  rw [A.move]
  rfl

theorem atomicProof (A : Predicate) (eqs : EqEnv Θ)
    (ord : Pf Θ (inductionF (box (box (atomic A s)))) 128) :
    Pf Θ (instanceFor A s) (2^243) := by
  rw [← atomicPrinciple]
  exact pad (ofOrdinary eqs ((A.small _ _).trans (by decide)) ord) (by decide)

def check (s : Site n) (q : Fin n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :=
  claim (s.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) u

theorem checkPrinciple (s : Site n) (q : Fin n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :
    principle s (check s q σ u) = ruleAt s q σ u := by
  unfold principle activeProgress children eval check
  rw [renClaim]
  rfl

def onNames (w : Site n) (σ : Fin r → Fin n) (u : HF.Formula (r+1)) :=
  check (w.map Fin.succ) 0 (Fin.succ ∘ σ) u

theorem nameProof (eqs : EqEnv Γ) (small : depth u ≤ F)
    (ord : Pf (Γ.map (rename Fin.succ)) (inductionF (box (box (onNames w σ u)))) 128) :
    Pf Γ (rule w σ u) D := by
  have j := claimDepth (w.map Fin.succ |>.map Fin.succ)
    (Fin.succ (0 : Fin (n+1))) 0 (Fin.succ ∘ Fin.succ ∘ σ) small
  have minor : depth (onNames w σ u) ≤ 2^250 := j.trans (by decide)
  have a := ofOrdinary (s:=w.map Fin.succ) eqs.fresh minor ord
  rw [onNames, checkPrinciple] at a
  have bound := ruleDepth w σ small
  apply a.allI.enlarge _ (by decide)
  unfold rule at bound
  unfold price K
  omega

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
