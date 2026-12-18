import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPolicy
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProject

/-! # Local form of one row rule

The assumptions are the actual antecedents of the closed row test
up to its parent entry. The table slot occurs afterwards.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open SetArithmetic (rename)
open Strong (Pf carry)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {p : Policy} {ρ : Fin (1+p.width) → Fin n}

def assumptions (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) :
    Nat → HF.Formula m → Prop
  | 0, _ => True
  | i+1, .imp a b => Pf Γ (rename ρ a) 0 ∧ assumptions Γ ρ i b
  | _, _ => False

def conclusion : Nat → HF.Formula m → HF.Formula m
  | 0, .imp _ b => b
  | i+1, .imp _ b => conclusion i b
  | _, q => q

abbrev Input (p : Policy) (Γ : List (HF.Formula n)) (ρ : Fin (1+p.width) → Fin n) :=
  assumptions Γ ρ p.count p.body

def result (p : Policy) := conclusion p.count p.body

private theorem mapUnder {k : Nat} {f : Fin k → Fin n} {q : HF.Formula k}
    (s : assumptions Γ f j q) (e : Force.extend g Γ Δ) : assumptions Δ (g ∘ f) j q := by
  induction j generalizing q with
  | zero => trivial
  | succ j ih =>
    cases q with
    | imp a b =>
      rw [assumptions] at s ⊢
      exact ⟨by rw [← Line.rename_comp]; exact carry e s.1, ih s.2⟩
    | _ => exact False.elim s

theorem Input.map (s : Input p Γ ρ) (e : Force.extend g Γ Δ) : Input p Δ (g ∘ ρ) :=
  mapUnder s e

def kind : Policy → Nat
  | .head | .tail | .zero | .next | .add | .mul => 0
  | _ => 1

theorem kindSmall (p : Policy) : p.kind ≤ 1 := by cases p <;> simp [kind]

private structure Slots (n : Nat) where
  code : Fin n
  stack : Fin n
  out : Fin n

private def slots : (p : Policy) → Slots (1+p.width)
  | .head => ⟨1,0,3⟩
  | .zero => ⟨2,1,0⟩
  | .constant _ => ⟨2,1,0⟩
  | .tail => ⟨5,1,0⟩
  | .next => ⟨2,1,0⟩
  | .neg => ⟨3,2,1⟩
  | .gate _ => ⟨3,2,1⟩
  | .add => ⟨0,7,6⟩
  | .mul => ⟨0,8,7⟩
  | .eq => ⟨0,7,6⟩
  | .lt => ⟨1,20,19⟩
  | .some => ⟨0,25,24⟩
  | .all => ⟨0,26,25⟩

def code (p : Policy) := p.slots.code
def stack (p : Policy) := p.slots.stack
def out (p : Policy) := p.slots.out

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
