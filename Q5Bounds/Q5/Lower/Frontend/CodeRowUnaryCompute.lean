import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

/-! # Building the two pair expressions and the successor used by the unary scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

/-- Numerical witnesses can be exposed under an arbitrary weakening,
before using the formula which limits them to the table radius. -/
def Compute (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (α : E) (k cost : Nat) : Prop :=
  ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u} {d : Nat},
    Force.extend g Γ Δ → Base Δ →
    (∀ {w : Nat} {Θ : List (HF.Formula w)} {h : Fin u → Fin w},
      Force.extend h Δ Θ → ∀ z, Tree Θ t.slots (h ∘ g ∘ f) t.reg α z k →
      Pf Θ .bot d) → Pf Δ .bot (d+cost)

theorem Compute.map (v : Compute Γ t f α k d) (j : Force.extend g Γ Δ) :
    Compute Δ t (g ∘ f) α k d :=
  fun i => v (Force.comp j i)

theorem Compute.reg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Compute Γ t f (.var j) k 0 := by
  intro u Δ g d i _ body
  have h : Tree Γ t.slots f t.reg (.var j) x k := by
    cases v with | reg r n => exact .reg r n
  exact body (Force.sameContext Δ) (g x) (h.map i)

theorem Compute.lit (hj : j ≤ 4) : Compute Γ t f (.lit j) k (2^225) := by
  intro u Δ g d i A body
  refine Tree.withLit (t:=t) (f:=g ∘ f) A hj ?_
  intro w Θ h e z hz
  exact body e z (hz.raise (Nat.zero_le _))

theorem Compute.pairing (l : Compute Γ t f α k d) (r : Compute Γ t f β k e) :
    Compute Γ t f (pair α β) (k+1) (2^225+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine Tree.withPair (t:=t) ((A.map j).map r') (hx.map r') hy ?_
  intro p Ω a w' z tree _
  exact body (Force.comp j (Force.comp r' w')) z tree

theorem Compute.adding (l : Compute Γ t f α k d) (r : Compute Γ t f β k e) :
    Compute Γ t f (plus α β) (k+1) (2^225+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine Tree.withAdd (t:=t) ((A.map j).map r') (hx.map r') hy ?_
  intro p Ω a w' z tree _
  exact body (Force.comp j (Force.comp r' w')) z tree

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
