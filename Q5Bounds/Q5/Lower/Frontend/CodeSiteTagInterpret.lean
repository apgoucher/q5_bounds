import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStructural
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedSelect
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClassify

/-! # Uniform truth of the fixed axioms

Read a closed axiom at any live stack, whose relevant prefix in this
case is empty. One bound works for all eight patterns, including
Choice and the unbounded superhuge axiom. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
open Probe.Logic.Special
open Probe.Logic.Special.Alignment (Atomic)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a b c r t x y z X Y Z W U D σ : Fin n} {Λ : List (HF.Formula 0)}

private theorem short (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel q (s 2) ρ)) (2^236) := by
  have atomic : AtomicStep := fun b l hk a x y u v => atom b l hk a x y u v
  have r := readAtStack atomic B p live w q sm valid na read
  exact pad (fromBi r (by rw [satDepth];decide) (by omega)) (by unfold score; omega)

theorem semantic (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel q (s 2) ρ)) (2^237) := by
  exact pad (short B p live w q sm valid na read) (by decide)

theorem interpretation (p : adjoinF ∈ Λ) : Interpretation G Λ := by
  intro n Γ s a σ B live num q safe sm truth read
  obtain ⟨ok,_,_⟩ := safe
  rw [patternCode] at read ok
  have small : depth (rel q (s 2) Fin.elim0) ≤ 1024 :=
    (depthRel q (s 2) Fin.elim0 (0 : Fin 1) (Fin.succ : Fin 0 → Fin 1)).le.trans sm
  have valid := short (ρ:=Fin.elim0) B p live (by trivial) q small ok num read
  have v : Pf Γ (rel q (s 2) Fin.elim0) 1000 := by
    unfold closedAt at truth
    rw [renameRel] at truth
    rw [show (fun _ : Fin 1 => s 2) ∘ (Fin.succ : Fin 0 → Fin 1) = Fin.elim0 from funext (fun i => i.elim0)] at truth
    exact truth
  have t := toBi valid (by rw [satDepth];decide) (by omega)
  exact pad (t.symm.use v (fit (by rw [depth,satDepth];omega))) (by decide)

theorem fixed (k : Available G Λ) (p : adjoinF ∈ Λ) :
    FixedRead G Λ :=
  fixedRead k (interpretation p)

theorem atRank : Available rankF Λ := by
  intro n Γ s B
  exact pad B.rank (by decide)

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem atConjunction {extra : HF.Formula 1} (sm : depth extra ≤ 2^245) :
    Available (andF rankF extra) Λ := by
  intro n Γ s B
  have v := B.rank
  have m : price (rename (fun _ => s 2) (andF rankF extra)) ≤ K := by
    have := rankDepth
    rw [price,depth_rename,depth_and,K]
    omega
  rw [Line.rename_and] at v m
  exact pad (v.left m) (by decide)

/-- Exact tag obligation, with only the schema tests and the choice of
the rank remaining. -/
theorem theory {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ u ∈ Λ, closedAtInput u ∈ Ω) (small : depth G ≤ 2^245)
    (k : Available G Λ) (p : adjoinF ∈ Λ)
    (scheme : SchemeRead G Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  discharge inc laws small (fixed k p) scheme

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
