import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectSupport
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

/-! # Allocate a fresh numerical answer from a justified rule

The chosen policy supplies the literal kind. The three pair operations
use the actual program, assignment and result. Consequently the caller
can request the enlarged table or hide its address in CanHit.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.Rejection.Trail (Fits done)
open DecoderArithmetic.Values (num)
open private Row.Rejection.Probe.Calc.literalChoice
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem Input.allocate (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (nc : AddSeed.Pf Γ (number (ρ p.code)) 0)
    (na : AddSeed.Pf Γ (number (ρ p.stack)) 0)
    (nb : AddSeed.Pf Γ (number (ρ p.out)) 0)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V i h r w, Included Δ (f W) V 200 → AddSeed.Pf Δ (number i) 0 →
        Address Δ p.kind i (f (ρ p.code)) (f (ρ p.stack)) (f (ρ p.out)) h r w →
        Pf Δ (.mem i V) 0 → Pf Δ (finite V) 0 →
        Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max k (d+2^236)) e + 2^228) := by
  let N := Q.imp .bot
  let D := max (max k (d+2^236)) e
  have i := Force.addContext Γ N
  have small := p.kindSmall
  have bad : Pf (N :: Γ) .bot (D+2^227+17000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=D+2^227+9901)
      (j:=p.kind) (h₀.basis.map i) (by omega) ?_) (by omega)
    intro m Δ f j t nt lab
    have k₁ := Force.comp i j
    refine withNumericAddress (d:=D+2^227+1) (h₀.basis.map k₁) nt lab
      (num k₁ nc) (num k₁ na) (num k₁ nb) ?_
    intro o Θ g l ix r w ni addr
    have k₂ := Force.comp k₁ l
    have ft := carry k₂ fw
    have va := carry k₂ ok
    have ans := carry k₂ out
    rw [renameFinite] at ft
    rw [renameAccepts] at va
    rw [Line.rename_comp] at ans
    have tab := congrArg (g ∘ f) atTable
    have result := (u.map k₂).withRow (e:=e) (Q:=rename (g ∘ f) Q) (h₀.map k₂)
      paid add tab ni addr ft va ans (by rw [depth_rename]; exact sz) (by
        intro m' Ξ a b V incl hit fin valid
        rw [Line.rename_comp]
        exact go (Force.comp k₂ b) V (a ix) (a (g t)) (a r) (a w) incl
          (num b ni) (addr.map b) hit fin valid)
    have no := carry (Force.comp j l) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    exact pad (ap no result) (by unfold D; omega)
  apply bad.impI.classical.enlarge _ (by unfold D; omega)
  simp only [N,price,K,depth]; omega

private theorem canOfMembership (sm : depth (combined Rest.rest) ≤ 1000)
    (member : Pf Γ (.mem i W) 0) (fw : Pf Γ (finite W) 0)
    (ok : Pf Γ (accepts (combined Rest.rest) W) 0) :
    Pf Γ (can (combined Rest.rest) i) 60 := by
  refine Fits.some (d:=48) W ?_ ((canSize sm i).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,renameAccepts]
  exact (done member).and ((done fw).and (done ok))

theorem Input.hit (u : Input p Γ ρ) (h₀ : Tag.Supplied Γ G s Λ)
    (paid : RawSeparate.sepF unionTest ∈ Λ) (add : adjoinF ∈ Λ)
    (atTable : ρ (shiftSlots 1 p.width 0) = W)
    (nc : AddSeed.Pf Γ (number (ρ p.code)) 0)
    (na : AddSeed.Pf Γ (number (ρ p.stack)) 0)
    (nb : AddSeed.Pf Γ (number (ρ p.out)) 0)
    (fw : Pf Γ (finite W) k) (ok : Pf Γ (accepts (combined Rest.rest) W) k)
    (out : Pf Γ (rename ρ p.result) d) :
    Pf Γ (CanHit (combined Rest.rest) p.kind (ρ p.code) (ρ p.stack) (ρ p.out))
      (max k d + 2^237) := by
  have sm : depth (combined Rest.rest) ≤ 1000 := combinedSize (Rest.small.trans (by decide))
  refine pad (u.allocate (e:=168) h₀ paid add atTable nc na nb fw ok out
    ((canHitSize sm p.kindSmall ..).trans (by decide)) ?_) (by omega)
  intro m Δ f i V ix h r w _ _ addr hit fin valid
  rw [canHitMap]
  exact hitAtAddress sm p.kindSmall addr (canOfMembership sm hit fin valid)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
