import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowStart

/-! Open a row in the caller's current context. Recreate the two stack
extensions of the original assignment, then apply the Collection window
to transfer the proof to the assignment with the new collection set. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}
variable {X R : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Propositional (lawSize)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem satShiftRoom (U D p q u v : Fin n) :
    price (Propositional.law (sat U D p u) (sat U D q v)) ≤ Strong.K :=
  fit ((lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)).trans (by decide))

theorem Rows.leave (s : Rows Γ (S 2) (S 3) p X R) (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body true (S 2) (S 4) (S 3) z p q) 120)
    (lX : Pf Γ (.mem X (S 2)) 0) (lb : Pf Γ (.mem b (S 2)) 0)
    (ly : Pf Γ (.mem y (S 2)) 0) (lh : Pf Γ (.mem h (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0)
    (ly₂ : Pf Γ (ordered y t v) 0)
    (lh₂ : Pf Γ (ordered h v w) 0)
    (src : Pf Γ (entry R y h) 0) :
    Pf Γ (sat (S 2) (S 3) q w) (2^237) := by
  refine pad (s.useEntry (Q:=sat (S 2) (S 3) q w) (d:=2^236+1000) A.ground.env src (by rw [satDepth]; decide) ?_) (by decide)
  intro m Δ f i u r ly₁ lh₁ given
  have j := carry i mark
  have k := carry i rt
  have o := carry i ly₂
  have t' := carry i lh₂
  rw [bodyMap] at j
  rw [Order.renameOrdered] at k o t'
  have result := collLaw (A.map i) paid (MP.numMap i nz) (carry i zero) j
    (carry i lX) (carry i lb) (carry i ly) (carry i lh) k ly₁ o lh₁ t'
  have z := result.left (satShiftRoom ..)
  rw [satMap]
  exact pad (ap z given) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
