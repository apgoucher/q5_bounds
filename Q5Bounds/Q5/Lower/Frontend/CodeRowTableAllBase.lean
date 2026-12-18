import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderMode

/-! # Contracts for the four fixed-label comparison rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Recognize (site)

abbrev OneOperand (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a x : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 18) x 3 →
    Fits Γ (t.view f p) remainingPrice

abbrev TwoOperands (p : P) : Prop :=
  ∀ {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n} {μ : Mode n}
    {z a b x y : Fin n}, Live Γ t f ρ μ z →
    Tree Γ t.slots f t.reg (.var 16) a 3 → Tree Γ t.slots f t.reg (.var 17) b 3 →
    Tree Γ t.slots f t.reg (.var 18) x 3 → Tree Γ t.slots f t.reg (.var 19) y 3 →
    Fits Γ (t.view f p) remainingPrice

structure ShortRules : Prop where
  app : OneOperand Stage.Clause.application
  relation : TwoOperands Stage.Clause.relation
  equality : TwoOperands Stage.Clause.equality
  negation : OneOperand Stage.Clause.negation

theorem Mode.Holds.contents {n : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin 17 → Fin n} {μ : Mode n} {l M v : Fin n}
    (h : μ.Holds Γ ρ l M v) :
    Contents Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) l M v := by
  cases μ with
  | subst N V => exact .subst (N:=N) (V:=V) h
  | one head N => exact .one (head:=head) (N:=N) h
  | inst e i a p q => exact .inst (erase:=e) (insert:=i) (x:=a) (p:=p) (q:=q) h

theorem Mode.room {n : Nat} (μ : Mode n) : remainingPrice ≤ μ.cap := by
  cases μ <;> simp only [cap] <;> decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
