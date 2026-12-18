import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectMatch
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectCongr
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoin

/-! # An arbitrary locally justified row supports all seventeen tests

A second reading of the singleton either has an incompatible header or
recovers all seven arguments of the original answer. The argument applies
to bounded quantifier rows with universal children.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
open GraphKit (depth depth_rename)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private shape templateSize from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectCongr
variable {W S : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

theorem resultDepth (p : Policy) : depth p.result ≤ 227 := by
  rw [shape,depth_rename]
  exact templateSize p

private theorem reverse (A : Base Γ) (h : Pf Γ (.eq x y) (2^228)) :
    Pf Γ (.eq y x) (2^229) := pad (Order.AtRank.symm (by decide) A.eq h) (by decide)

theorem replay (A : Base Γ) (paid : Input p Γ ρ) (other : Input q Γ σ)
    (shared : σ (shiftSlots 1 q.width 0) = ρ (shiftSlots 1 p.width 0))
    (out : Pf Γ (rename ρ p.result) d)
    (same : q.kind = p.kind) (c : Pf Γ (.eq (σ q.code) (ρ p.code)) (2^228))
    (a : Pf Γ (.eq (σ q.stack) (ρ p.stack)) (2^228))
    (b : Pf Γ (.eq (σ q.out) (ρ p.out)) (2^228)) :
    Pf Γ (rename σ q.result) (d+2^235) := by
  by_cases h : q = p
  · subst q
    have M : Match p Γ ρ σ := ⟨A,paid,other,shared.symm,reverse A c,reverse A a,reverse A b⟩
    exact congr A p ρ σ M.agree out
  have no := exclude A other paid same h c
  have size := q.resultDepth
  apply (extra ((rename σ q.result).imp .bot) no).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename]; omega

theorem Input.supports (u : Input p Γ ρ) (A : Base Γ) (row : SingleRow Γ S i)
    (addr : Address Γ p.kind i (ρ p.code) (ρ p.stack) (ρ p.out) h r w)
    (out : Pf Γ (rename ρ p.result) d) :
    Supports Γ S (ρ (shiftSlots 1 p.width 0)) (d+2^236) := by
  refine Supports.pad (supportedOfInput (d:=d+2^235+3000) ?_) (by omega)
  intro q m Δ g j τ shared other hit
  refine pad (readSingle (d:=d+2^235) (A.map j) (row.map j) (addr.map j) p.kindSmall
    q.kindSmall hit ?_ ?_) (by omega)
  · rw [depth_rename]
    exact q.resultDepth.trans (by decide)
  intro k Θ f i same ce ae be
  rw [Line.rename_comp]
  have t := carry (Force.comp j i) out
  rw [Line.rename_comp] at t
  exact replay (A.map (Force.comp j i)) (u.map (Force.comp j i)) (other.map i)
    (congrArg f shared) t same ce ae be

theorem Input.withRow (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (ni : AddSeed.Pf Γ (number i) 0)
    (addr : Address Γ p.kind i (ρ p.code) (ρ p.stack) (ρ p.out) h r w)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Included Δ (f W) V 200 → Pf Δ (.mem (f i) V) 0 → Pf Δ (finite V) 0 →
      Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max k (d+2^236)) e + 2^227) := by
  refine withAdjoin h₀ paid add ni fw ok ?_ sz go
  intro m Δ f j S row
  have h := carry j out
  rw [Line.rename_comp] at h
  rw [← atTable]
  exact (u.map j).supports (h₀.basis.map j) row (addr.map j) h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
