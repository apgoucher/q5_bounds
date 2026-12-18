import Q5Bounds.Q5.Lower.Frontend.CodeSearchSameInduction
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # Equality of two numerical arguments on the verifier site

The upward implication uses uniqueness across arbitrary check graphs.
The downward implication uses the closed membership induction of Same.run.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

attribute [local irreducible] checkAt

theorem fromGround (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (l : Pf Γ (checkAt x a) T) (u : Pf Γ (checkAt y b) T) :
    Pf Γ ((HF.Formula.eq a b).imp (eqAt w p x y)) (2^247) := by
  let D := HF.Formula.eq a b :: Force.valid w p :: checkAt y b :: checkAt x a :: Γ
  have i : Force.extend id Γ D := Force.comp (addContext Γ (checkAt x a))
    (Force.comp (addContext _ (checkAt y b))
      (Force.comp (addContext _ (Force.valid w p)) (addContext _ (.eq a b))))
  have t : CheckRules D w := r.map i
  have e := checkedEqual (x:=x) (y:=y) (c:=a) (a:=b) t.eq t.unique
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have h := toForced (p:=p) t.eq t.data (get (.tail _ List.mem_cons_self)) e
  have k : Pf Γ ((checkAt x a).imp ((checkAt y b).imp
      ((Force.valid w p).imp ((HF.Formula.eq a b).imp (eqAt w p x y))))) (J+8008) := by
    apply h.impI.impI.impI.impI.enlarge _ le_rfl
    have c := checkDepth x a
    have d := checkDepth y b
    have b := eqDepth w p x y
    simp only [price,K,Force.valid,depth]
    omega
  exact pad (ap (ap (ap k l) u) v) (by decide)

theorem toGround (h : Pf Γ (allChecks w) (2^246+31)) (v : Pf Γ (Force.valid w p) T)
    (l : Pf Γ (checkAt x a) T) (u : Pf Γ (checkAt y b) T) :
    Pf Γ ((eqAt w p x y).imp (.eq a b)) (2^247) := by
  have d := claimDepth (w.map Fin.succ) 0
  have t := (h.allE a).enlarge
    (max_le le_rfl (show price (.all (claim (w.map Fin.succ) 0)) ≤ K by
      simp only [price,depth,K]; omega)) le_rfl
  rw [renClaim] at t
  change Pf Γ (claim w a) (2^246+33) at t
  let q := eqAt w p x y
  have b := useClaim (Order.extra q t) (Order.extra q l) (Order.extra q u)
    (Order.extra q v) (get List.mem_cons_self)
  apply b.impI.enlarge _ (by decide)
  have s := eqDepth w p x y
  simp only [price,depth,K,q]
  omega

theorem same (r : CheckRules Γ w) (s : GroundNaturals Γ) (law : Order.closed n ax ∈ Γ) :
    Agrees Γ w (HF.Formula.eq (0 : Fin 2) 1) := by
  have h := run r s law
  intro _ m Δ f i p σ τ v t
  have g := carry i h
  rw [allChecks,rename,renClaim] at g
  change Pf Δ (allChecks (w.map f)) (2^246+31) at g
  have above := fromGround (r.map i) v (t.check 0) (t.check 1)
  have below := toGround g v (t.check 0) (t.check 1)
  have e : 2^247 ≤ cost (HF.Formula.eq (0 : Fin 2) 1) := of_decide_eq_true rfl
  exact ⟨pad above e,pad below e⟩

variable {Ω : List (HF.Formula 1)}

theorem setup (i : Atoms.Equation.Instances Ω) (law : closedAtInput ax ∈ Ω) :
    Agrees (atSite (setupTheory Ω)) progressSite (HF.Formula.eq (0 : Fin 2) 1) :=
  same (setupChecks i (setupFamily Ω)) (setupGround Ω)
    (.tail _ (Order.Compose.source (k:=11) (setupKept law)))

/-- The one extra induction instance is provided by Same.insert. -/
theorem built (Ω : List (HF.Formula 1)) :
    Agrees (atSite (setupTheory (withCollection (augment Ω)))) progressSite
      (HF.Formula.eq (0 : Fin 2) 1) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
