import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePatternBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableExact

/-! # Generate the wrapper code and its parse in the same extension

Every node in the arithmetic expression names the actual code used by
the semantic derivation. The two holes retain their register addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open MatrixEval.RejectPath (Pattern)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MP.Witness.Reach (Base)
open Probe.Logic (Read)
open Probe.Logic.Special.Counter (Exact Generate)
variable {n m d h : Nat} {Γ : List (HF.Formula n)}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {p q x : Fin n} {goal : MatrixEval.P}

private def fee : Pattern → Nat
  | .x | .y | .z | .w => 0
  | .lit i => 1500 * i + 1000
  | .node l r => 3300 + fee r + fee l

private def shallow : Pattern → Nat → Bool
  | .x, _ | .y, _ | .z, _ | .w, _ => true
  | .lit i, _ => decide (i ≤ 31)
  | .node .., 0 => false
  | .node l r, h+1 => shallow l h && shallow r h

private theorem buildCode (a : Pattern) (ok : shallow a h = true)
    (rx : Tree Γ st.slots ρ st.reg (.var 16) p 3)
    (ry : Tree Γ st.slots ρ st.reg (.var 17) q 3) :
    Generate Γ st ρ (atRegisters a) h (fee a) := by
  induction a generalizing h with
  | x | z => exact Generate.reg rx
  | y | w => exact Generate.reg ry
  | lit i => exact Generate.lit (of_decide_eq_true ok)
  | node l r left right =>
    cases h with
    | zero => contradiction
    | succ j =>
      rw [shallow,Bool.and_eq_true] at ok
      exact Generate.node (left ok.left) (right ok.right)

private theorem parseCode (a : Pattern)
    (rx : Tree Γ st.slots ρ st.reg (.var 16) p 3)
    (ry : Tree Γ st.slots ρ st.reg (.var 17) q 3)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (e : Exact Γ st ρ (atRegisters a) x h) :
    AddSeed.Pf Γ (number x) 0 ∧ Read Γ p q p q a x := by
  induction a generalizing x h with
  | x =>
    change Exact Γ st ρ (.var 16) x h at e
    rw [e.regEq rx]; exact ⟨np,.x⟩
  | y =>
    change Exact Γ st ρ (.var 17) x h at e
    rw [e.regEq ry]; exact ⟨nq,.y⟩
  | z =>
    change Exact Γ st ρ (.var 16) x h at e
    rw [e.regEq rx]; exact ⟨np,.z⟩
  | w =>
    change Exact Γ st ρ (.var 17) x h at e
    rw [e.regEq ry]; exact ⟨nq,.w⟩
  | lit i =>
    change Exact Γ st ρ (.lit i) x h at e
    cases e with
    | lit n _ tag => exact ⟨n,.lit (tag.enlarge (by decide) le_rfl)⟩
  | node l r left right =>
    change Exact Γ st ρ (.bin .pair (atRegisters l) (atRegisters r)) x h at e
    cases e with
    | node n eq u v =>
      obtain ⟨ni,i⟩ := left u
      obtain ⟨nj,j⟩ := right v
      exact ⟨n,.pair (ni.enlarge (by decide) le_rfl) (nj.enlarge (by decide) le_rfl)
        (eq.enlarge (by decide) le_rfl) i j⟩

theorem wrapAt (A : Base Γ) (k : Bool) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (go : ∀ {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ x, AddSeed.Pf Θ (number x) 0 → Read Θ (g p) (g q) (g p) (g q) (wrapped k) x →
      Tree Θ st.slots (g ∘ ρ) st.reg (outline k) x 16 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+2^230) := by
  have u : Tree Γ st.slots ρ st.reg (.var 16) p 3 := .reg rx (AddSeed.pad np (by decide))
  have v : Tree Γ st.slots ρ st.reg (.var 17) q 3 := .reg ry (AddSeed.pad nq (by decide))
  have b : Generate Γ st ρ (atRegisters (wrapped k)) 16 (fee (wrapped k)) :=
    buildCode (st:=st) (h:=16) (wrapped k) (by cases k <;> decide) u v
  have cost : fee (wrapped k) ≤ 1000000 := by cases k <;> decide
  intro sm
  refine Strong.pad (b.atValue (d:=d) A sm ?_) (by omega)
  intro o Θ g l x h
  obtain ⟨nx,r⟩ := parseCode (st:=st) (wrapped k) (u.map l) (v.map l)
    (DecoderArithmetic.Values.num l np) (DecoderArithmetic.Values.num l nq) h
  rw [wrapEq] at h
  exact mapped (go l x nx r h.tree) sm

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
