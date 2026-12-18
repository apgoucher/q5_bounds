import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicWire

/-! # Propositional equations at the decoded occurrences

The finite check only inspects the tags of the twenty syntactic
templates. At an actual assignment each node uses the two equations
for its own operands from the given wiring. The satisfaction proofs
for the two subtrees can be combined in parallel.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open MP (sat satDepth)
open HistoryAgreement.Graph (Ground)
open Strong (Pf get pad fit)
open Propositional (Tree schema equations eqnSize)
open GraphKit (depth depth_and)

variable {n k : Nat} {Γ : List (HF.Formula n)} {U D σ : Fin n} {ρ : Pattern → Fin n}

private def opcodes : Tree → Bool
  | .neg u => opcodes u
  | .bin op u v => decide (op ∈ [5,6,7,8]) && (opcodes u && opcodes v)
  | _ => true

private theorem allowed : ∀ k : Fin 20, opcodes (schema k) = true := by
  decide +kernel

private theorem variableCase : Pf Γ Propositional.tick (2^233) := by
  have h : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
  exact h.impI.enlarge (of_decide_eq_true rfl) (by decide)

private def Result (Γ : List (HF.Formula n)) (ρ : Pattern → Fin n) (U D σ : Fin n) (u : Tree) :=
  u.height ≤ 4 → opcodes u = true → Pf Γ (number (ρ u.code)) 512 → Wired Γ ρ u →
    Pf Γ (equations (fun p => sat U D (ρ p) σ) u) (2^233+48*u.height)

private theorem atConst (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (v : Bool) : Result Γ ρ U D σ (.const v) := by
  intro _ _ num w
  rw [Wired] at w
  obtain ⟨t,r,nt,nr,tag,zero,outer⟩ := w
  have z := Gate.constant (D:=D) v A G live num (pad nt (by decide)) (pad nr (by decide)) tag outer zero
  rw [equations]
  exact pad z (Nat.le_add_right _ _)

private theorem atNeg (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (u : Tree) (ih : Result Γ ρ U D σ u) : Result Γ ρ U D σ (.neg u) := by
  intro ht ok num w
  rw [Wired] at w
  obtain ⟨t,nt,nu,tag,outer,child⟩ := w
  have h := pad (e:=512) nu (by decide)
  have l := Gate.neg (D:=D) A G live num (pad nt (by decide)) h tag outer
  let f := fun p => sat U D (ρ p) σ
  have low : Propositional.Small f := fun _ => (satDepth ..).le.trans (by decide)
  have sz := eqnSize low (.neg u)
  rw [Tree.height] at ht
  rw [opcodes] at ok
  have r := ih (by omega) ok h child
  rw [equations,Tree.height] at sz ⊢
  exact pad (l.andI r (fit (sz.trans (by omega)))) (by omega)

private theorem atBin (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (op : Nat) (u v : Tree) (left : Result Γ ρ U D σ u) (right : Result Γ ρ U D σ v) :
    Result Γ ρ U D σ (.bin op u v) := by
  intro ht ok num w
  let f := fun p => sat U D (ρ p) σ
  have low : Propositional.Small f := fun _ => (satDepth ..).le.trans (by decide)
  rw [Wired] at w
  obtain ⟨t,r,nu,nv,tag,outer,inner,wu,wv⟩ := w
  rw [opcodes,Bool.and_eq_true,Bool.and_eq_true] at ok
  have hu := pad (e:=512) nu (by decide)
  have hv := pad (e:=512) nv (by decide)
  have parent := Gate.binary (D:=D) op (of_decide_eq_true ok.1) A G live num
    hu hv tag outer inner
  rw [Tree.height] at ht
  have l := left (by omega) ok.2.1 hu wu
  have h := right (by omega) ok.2.2 hv wv
  have sz := eqnSize low (.bin op u v)
  rw [equations,Tree.height] at sz ⊢
  have children := l.andI h (fit (by
    have a := eqnSize low u
    have b := eqnSize low v
    rw [depth_and]
    change max (depth (equations f u)) (depth (equations f v)+1) + _ ≤ _
    omega))
  exact pad (parent.andI children (fit (sz.trans (by omega)))) (by omega)

private theorem atTree (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (u : Tree) : Result Γ ρ U D σ u := by
  induction u with
  | x | y | z =>
    intro _ _ _ _
    simp only [equations,Tree.height,Nat.mul_zero,Nat.add_zero]
    exact variableCase
  | const v => exact atConst A G live v
  | neg u ih => exact atNeg A G live u ih
  | bin op u v l r => exact atBin A G live op u v l r

theorem evaluate (hk : k < 20) (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (num : Pf Γ (number (ρ (schema k).code)) 512) (w : Wired Γ ρ (schema k)) :
    Pf Γ (equations (fun p => MP.sat U D (ρ p) σ) (schema k)) (2^234) := by
  have ht : (schema k).height ≤ 4 := (Propositional.checked ⟨k,hk⟩).1
  exact pad (atTree A G live (schema k) ht (allowed ⟨k,hk⟩) num w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
