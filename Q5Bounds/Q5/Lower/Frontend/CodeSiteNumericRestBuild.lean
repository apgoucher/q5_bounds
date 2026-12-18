import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCheck

/-! # Constructing shared representatives for a finite list of coding operations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Row.MP.Witness.Reach (Base)
variable {d k : Nat} {gs : List (Guard k)} {ρ : Fin k → Fin n} {goal : P}

def Guard.dest : Guard k → Fin k
  | .lit i _ => i
  | .pair _ _ i => i

def Guard.ready : Guard k → Bool
  | .lit .. => true
  | .pair x y z => decide (z.val < x.val ∧ z.val < y.val ∧ x.val+1 < k ∧ y.val+1 < k)

def ordered : List (Guard k) → Bool
  | [] => true
  | q::qs => q.ready && (q.dest.val == qs.length) && ordered qs

/-- W is the last parameter and need not be a number. -/
def Built (Γ : List (HF.Formula n)) (ρ : Fin k → Fin n) (j : Nat) :=
  ∀ i, j ≤ i.val → i.val+1 < k → AddSeed.Pf Γ (number (ρ i)) 0

theorem emitGuard (A : Base Γ) (q : Guard k) (ok : q.ready)
    (vals : Built Γ ρ (q.dest.val+1))
    (run : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ → ∀ z,
      AddSeed.Pf Δ (number z) 0 →
      (∀ {p} {Ξ : List (HF.Formula p)} {h : Fin o → Fin p}, Force.extend h Δ Ξ →
        ∀ τ : Fin k → Fin p, τ q.dest = h z →
          (∀ i, q.dest.val < i.val → τ i = h (g (ρ i))) → supplied Ξ τ [q]) →
      Fits Δ (t.view (g ∘ f) goal) d) :
    Fits Γ (t.view f goal) (d+50000) := by
  cases q with
  | lit i j =>
    refine labelAt (j:=j.val) A (by omega) ?_
    intro o Δ g e z nz hz
    refine run e z nz ?_
    intro p Ξ h l τ r _
    change τ i = h z at r
    exact ⟨r.symm ▸ Index.liftNum l hz,trivial⟩
  | pair x y z =>
    have hy : z.val < x.val ∧ z.val < y.val ∧ x.val+1 < k ∧ y.val+1 < k :=
      of_decide_eq_true ok
    refine Fits.pad (pairAt (d:=d) A (AddSeed.pad (vals x hy.1 hy.2.2.1) (by decide))
      (AddSeed.pad (vals y hy.2.1 hy.2.2.2) (by decide)) ?_) (by omega)
    intro o Δ g e u nu hu
    refine run e u nu ?_
    intro p Ξ h l τ r keep
    change τ z = h u at r
    have pw := DecoderArithmetic.Values.carry l hu
    rw [Line.rename_pair] at pw
    refine ⟨?_,trivial⟩
    rw [keep x hy.1,keep y hy.2.1,r]
    exact pw

theorem build (A : Base Γ) (ok : ordered gs) (vals : Built Γ ρ gs.length)
    (run : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ τ : Fin k → Fin o, (∀ i, gs.length ≤ i.val → τ i = g (ρ i)) →
      Built Δ τ 0 → supplied Δ τ gs → Fits Δ (t.view (g ∘ f) goal) d) :
    Fits Γ (t.view f goal) (d+50000*gs.length) := by
  induction gs generalizing n with
  | nil =>
    exact run (Force.sameContext Γ) ρ (fun _ _ => rfl) vals trivial
  | cons q qs ih =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨valid,out⟩,tail⟩ := ok
    rw [List.length_cons] at vals ⊢
    refine Fits.pad (emitGuard (d:=d+50000*qs.length) (ρ:=ρ) A q valid (out.symm ▸ vals) ?_)
      (by omega)
    intro o Δ g e z nz hz
    let σ : Fin k → Fin o := fun i => if i = q.dest then z else g (ρ i)
    have rest : Built Δ σ qs.length := by
      intro i h sm
      unfold σ
      split
      · exact nz
      · exact num e (vals i (by omega) sm)
    refine ih (A.map e) tail rest ?_
    intro p Ξ h l τ agree numbers laws
    have unchanged : ∀ i, q.dest.val < i.val → τ i = h (g (ρ i)) := by
      intro i hi
      rw [agree i (by omega)]
      simp only [σ,if_neg (show i ≠ q.dest by omega)]
    have head := hz l τ (by rw [agree q.dest (by omega)]; simp [σ]) unchanged
    refine run (Force.comp e l) τ (fun i hi => unchanged i (by rw [List.length_cons] at hi; omega))
      numbers ?_
    cases q <;> exact ⟨head.1,laws⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
