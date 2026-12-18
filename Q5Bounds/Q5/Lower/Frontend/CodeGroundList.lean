import Q5Bounds.Q5.Lower.Frontend.CodeEquationInstances
import Q5Bounds.Q5.Lower.Frontend.CodeGroundInduct
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Registering finite families of ground deductions

A registration keeps the deduction in the original setup together with
the formula *before* closing its parameter slots. After extending the
context we can supply several instances at once, each at its own tuple.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical (context)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Line.Ground (inductionF depth_induction)
open GraphKit (depth)
open Force (Pf get pad)
open SetArithmetic (rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d : Nat} {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {f : Fin n → Fin m}

/-- The price of closing a formula is paid at setup. The field
`safe` licenses specialisation at the rank of the set frontend. -/
structure Rule where
  arity : Nat
  body : HF.Formula arity
  count : arity ≤ 32
  safe : depth body + arity ≤ 2^252+32
  rank : Nat
  height : Nat
  proof : Source.Deduction context (GraphKit.ambient (Foundation.close body) Fin.elim0) rank height
  rankOk : rank ≤ 2^255
  heightOk : height ≤ 2^253 + 4700

def Rule.sentence (r : Rule) := Foundation.close r.body

/-- Slot zero of the open scheme names the bounding set. -/
def Rule.separate (P : HF.Formula (n+1)) (a : n ≤ 9) (s : depth P ≤ 1000) : Rule :=
  ⟨n+1, PathSeparate.schema P, by omega, by rw [PathSeparate.schemaDepth]; omega,
   32768, 27123, PathSeparate.sepGround P a s, by decide, by decide⟩

/-- The induction subject is already bound. All other slots remain open. -/
def Rule.induct (P : HF.Formula (n+1)) (a : n ≤ 32) (s : depth P ≤ 2^251) : Rule :=
  ⟨n, inductionF P, a, by rw [depth_induction]; omega,
   2^255, 2^253 + 4636 + 2*n, inductionAt P a s, le_rfl, by omega⟩

def install (rs : List Rule) (Ω : List (HF.Formula 1)) :=
  rs.map (fun r => closedAtInput r.sentence) ++ Ω

variable {rs ts : List Rule} {r : Rule}

theorem installed (hr : r ∈ rs) (Ω : List (HF.Formula 1)) :
    closedAtInput r.sentence ∈ install rs Ω :=
  List.mem_append_left _ (List.mem_map_of_mem (f:=fun r => closedAtInput r.sentence) hr)

/-- Mixed lists can be added to any previously funded input. -/
theorem background (rs : List Rule) (b : Background Ω) : Background (install rs Ω) := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    have paid := closedAtSetup (p:=t.sentence) t.proof
    have ht := t.heightOk
    exact b.consClosed paid (t.rankOk.trans (by decide)) (by omega) _ List.mem_cons_self
  · exact b _ h

def Ready (Γ : List (HF.Formula n)) (rs : List Rule) : Prop :=
  ∀ r ∈ rs, Order.closed n r.sentence ∈ Γ

theorem Ready.ofClosed (h : Atoms.Equation.Closed Γ (install rs Ω)) : Ready Γ rs :=
  fun _ hr => h _ (installed hr Ω)

theorem Ready.restrict (h : Ready Γ rs) (i : ts ⊆ rs) : Ready Γ ts :=
  fun _ hr => h _ (i hr)

theorem Ready.map (h : Ready Γ rs) (i : Force.extend f Γ Δ) : Ready Δ rs := by
  intro r hr
  have a := i _ (h _ hr)
  rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun i => i.elim0)] at a
  exact a

theorem Ready.specialise (h : Ready Γ rs) (i : r ∈ rs) (σ : Fin r.arity → Fin n) :
    Pf Γ (rename σ r.body) (2*r.arity) :=
  Foundation.reopenAt σ r.safe (h r i)

theorem Ready.separate {P : HF.Formula (k+1)} {a : k ≤ 9} {s : depth P ≤ 1000}
    (h : Ready Γ rs) (i : Rule.separate P a s ∈ rs) (x : Fin n) (σ : Fin k → Fin n) :
    Pf Γ (rename (Fin.cases x σ) (PathSeparate.schema P)) (2*(k+1)) :=
  h.specialise i (Fin.cases x σ)

theorem Ready.induct {P : HF.Formula (k+1)} {a : k ≤ 32} {s : depth P ≤ 2^251}
    (h : Ready Γ rs) (i : Rule.induct P a s ∈ rs) (σ : Fin k → Fin n) :
    Pf Γ (rename σ (inductionF P)) (2*k) :=
  h.specialise i σ

/-- Each use chooses its own arguments. Repeated uses are allowed. -/
structure Use (rs : List Rule) (n : Nat) where
  rule : Rule
  index : rule ∈ rs
  args : Fin rule.arity → Fin n

def Use.formula (u : Use rs n) := rename u.args u.rule.body

variable {X : HF.Formula n}

/-- Height increases by a common upper bound on the opening costs.
There is no dependence on the number of uses. -/
theorem Ready.dischargeAt (h : Ready Γ rs) (xs : List (Use rs n))
    (c : ∀ x ∈ xs, 2*x.rule.arity ≤ k) (a : Pf (xs.map Use.formula ++ Γ) X d) :
    Pf Γ X (k+d) := by
  apply a.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with e | e
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
    exact pad (h.specialise x.index x.args) (c x hx)
  · exact get e

theorem Ready.discharge (h : Ready Γ rs) (xs : List (Use rs n))
    (a : Pf (xs.map Use.formula ++ Γ) X d) : Pf Γ X (64+d) :=
  h.dischargeAt xs (fun x _ => Nat.mul_le_mul_left 2 x.rule.count) a

end Q5Bounds.Frontend.SetProof.GroundRules
end
