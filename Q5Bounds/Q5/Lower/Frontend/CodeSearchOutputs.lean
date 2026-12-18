import Q5Bounds.Q5.Lower.Frontend.CodeSearchFunction
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSuccessor
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUnique

/-! # Totality in the verifier and comparison of successors

The ground calculations may use a smaller rank and a fixed input proof
height. Substitution for the two number tests restores the verifier's
arbitrary arguments without repeating any graph inductions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

open DecoderArithmetic.Values (successorAt)

private theorem supplyNumbers
    (a₀ : Data Γ) (na : Pf Γ (number a) T) (nb : Pf Γ (number b) T)
    (proveValue : ∀ {m} {Δ : List (HF.Formula m)} {x y : Fin m}, Data Δ →
      AddSeed.Pf Δ (number x) 512 → AddSeed.Pf Δ (number y) 512 →
      AddSeed.Pf Δ (value R x y) 3000) : Pf Γ (value R a b) (2^250) := by
  let D := number a :: number b :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have g := proveValue (x:=a) (y:=b) (a₀.map i) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  apply pad (g.supplyAll (e:=T) (by decide) ?_) (by decide)
  intro z hz
  simp only [D,List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact na
  · exact nb
  · exact get hz

theorem successor (A : Data Γ) (r : CheckRules Γ w)
    (c : NameClosure Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31)) :
    Agrees Γ w ArithmeticPath.canonical.succ := by
  have k : Test Γ w Successor.R := by
    refine ⟨of_decide_eq_true rfl,r,e,?_,?_,?_⟩
    · intro m Δ f i x y nx ny
      apply supplyNumbers (A.map i) nx ny
      intro l Ξ u v t nu _
      exact AddSeed.pad (successorAt t nu) (by decide)
    · intro m Δ f i
      exact Successor.forward (r.map i)
    · intro m Δ f i
      exact Successor.unique (r.map i) (c.map i)
  exact k.agrees.reindex (three 0 0 (1 : Fin 2))

def Above (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
    Pf Δ (rename σ R) T → Pf Δ (tr (w.map f) p τ R) (96*T)

def Uniqueness (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p}, Pf Δ (Force.valid (w.map f) p) T →
    ForcedUnique.Results Δ (w.map f) p (96*T)

theorem add (A : Data Γ) (r : CheckRules Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31))
    (l : Above Γ w symbols.add) (j : Uniqueness Γ w) : Agrees Γ w symbols.add := by
  apply Test.agrees
  refine ⟨DecoderArithmetic.Values.addSize,r,e,?_,l,?_⟩
  · intro m Δ f i x y nx ny
    exact supplyNumbers (A.map i) nx ny (fun k u v => AddSeed.pad (k.sum u v) (by decide))
  · intro m Δ f i p x y u v vp hx hy hu hv a b
    exact pad ((j i vp).addAt (r.map i).data.order vp hx hy hu hv a b) (by decide)

theorem mul (A : Data Γ) (r : CheckRules Γ w) (e : Pf Γ (Same.allChecks w) (2^246+31))
    (l : Above Γ w symbols.mul) (j : Uniqueness Γ w) : Agrees Γ w symbols.mul := by
  apply Test.agrees
  refine ⟨DecoderArithmetic.Values.mulSize,r,e,?_,l,?_⟩
  · intro m Δ f i x y nx ny
    exact supplyNumbers (A.map i) nx ny (fun k u v => AddSeed.pad (k.mulAt u v) (by decide))
  · intro m Δ f i p x y u v vp hx hy hu hv a b
    exact pad ((j i vp).mulAt (r.map i).data.order vp hx hy hu hv a b) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
