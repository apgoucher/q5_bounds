import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindowStart

/-! # Separation on all subsequent assignments

Choose the observation stack after filtering. Its head and tail arrive
from the two universal quantifiers of the Separation instance. The window
law transfers between this stack and every possible filtering witness.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

theorem Separated.law (w : Separated Γ S x X p b) (a : Supplied Γ G S Λ)
    (paid : adjoinF ∈ Λ)
    (nz : Pf Γ (number z) 0) (zero : Pf Γ (empty z) 0)
    (mark : Pf Γ (body false (S 2) (S 4) (S 3) z p p) 120)
    (ly : Pf Γ (.mem y (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0) (ry : Pf Γ (ordered y t v) 0) :
    Pf Γ (Row.Propositional.law (.mem y b)
      (andF (.mem y x) (sat (S 2) (S 3) p v))) (2^236+2^228) := by
  obtain ⟨lX,lx,lb,B,lB,ls,r⟩ := w
  have h : SepShift Γ (S 2) (S 3) p y B v := by
    intro m Δ f e u o
    have j := carry e mark
    have k := carry e ls
    have q := carry e rt
    have t' := carry e ry
    rw [bodyMap] at j
    rw [Order.renameOrdered] at k q t'
    exact sepLaw (a.map e) paid (MP.numMap e nz) (carry e zero) j
      (carry e lX) (carry e lx) (carry e lb) (carry e ly) k q o t'
  exact h.result a.ground ly lB r

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
