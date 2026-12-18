import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

/-! # Using a substitution slot on a future stack

Opening the stored assignment first selects a vector entry. Its
certificate then accepts the actual term for the variable and any
future stack agreeing on all free variables, in particular the
current right stack itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry fit ap)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap freeSelf)
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open private Line.rename_number Line.rename_ex Line.rename_pair Line.rename_num
  Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
  {i a U T N v z s t y w : Fin n}

theorem settledAt (p : Pf Γ (settled U T N v s t) d)
    (ni : Pf Γ (number i) 512) (lt : Pf Γ (.mem i N) e)
    (nw : Pf Γ (number w) 512) (entry : Pf Γ (getF v i w) k) :
    Pf Γ (supply U T s t i w) (max (max d e) (max k 512)+10) := by
  have sz := settledSize U T N v s t
  have p' := (p.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,rename] at p'
  have q := ap (ap p' ni) lt
  simp only [settled,depth] at sz
  have q' := (q.allE w).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_number,rename,getMap,supplyMap] at q'
  exact pad (ap (ap q' nw) entry) (by omega)

theorem supplyAt (p : Pf Γ (supply U T s t i w) d)
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged 1 a i) 0)
    (ly : Pf Γ (.mem y U) 8192) (agree : Pf Γ (free T t y) e) :
    Pf Γ (same T s y a w) (max (max d e) 8192+10) := by
  have sz := supplySize U T s t i w
  have p' := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair] at p'
  have q := ap (ap p' na) tag
  simp only [supply,depth] at sz
  have q' := (q.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,freeMap,sameMap] at q'
  exact pad (ap (ap q' ly) agree) (by omega)

open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase)
open Row.Rejection.Probe.Logic.Refl (terms)

theorem replacement {f : Fin 17 → Fin n} (scope : Force.extend f Rejection.seeded Γ)
    (ni : Pf Γ (number i) 512) (lt : Pf Γ (.mem i N) (2^231))
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged 1 a i) 0)
    (nw : Pf Γ (number w) 512) (entry : Pf Γ (getF v i w) 0) :
    Pf Γ (compare false (f (site 2)) (f (site 4)) (f (site 3)) N v z a w)
      (2^231 + 140) := by
  refine pad (compareIntro (d:=2^231 + 120) ?_) (by decide)
  intro m Δ g j s t eqs
  have a₀ := MP.parts eqs ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  have ctx : Force.extend (g ∘ f) Rejection.seeded Δ := Force.comp scope j
  have live := pad a₂.1 (show 72 ≤ 8192 by decide)
  have agree := freeSelf (lookupBase.map ctx) (decoderGround.map ctx) (terms ctx) live
  have v₀ := carry j entry
  rw [getMap] at v₀
  have picked := settledAt a₀.1 (MP.numMap j ni) (carry j lt) (MP.numMap j nw) v₀
  change Pf Δ (same (g (f (site 4))) s t (g a) (g w)) _
  exact pad (supplyAt picked (MP.numMap j na) (MP.Tag.mapTag j tag) live agree) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
