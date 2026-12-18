import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRule

/-! A single regular level houses all literal children of the old name
and their images. The level is chosen before the children. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K named get pad comp carry)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Order.Compose (Hit done)
open Atoms.Equation (openOne)
open Greatest.Permutation.Diagonal (components down)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U V Y W M L H B k p q x y z δ : Fin n} {t : Fin 6 → Fin n}
  {ps : List (HF.Formula 5)} {Q : HF.Formula n}

structure Bounds (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U δ V : Fin n) : Prop where
  frame : Decide.CheckRank.Frame Γ δ V
  rise : Pf Γ (.mem δ (α 11)) 24
  children : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x, Pf Δ (Child (f U) x) 512 →
    Pf Δ (.mem x (f S)) T ∧ Inside Δ (targetSite (f ∘ α)) (f V) x T ∧
    ∀ y, Pf Δ (entry (f (α 5)) x y) 512 → Inside Δ (targetSite (f ∘ α)) (f V) y T

theorem Bounds.map (a : Bounds Γ α S U δ V) (i : Force.extend f Γ Δ) :
    Bounds Δ (f ∘ α) (f S) (f U) (f δ) (f V) :=
  ⟨a.frame.map i,carry i a.rise,fun j => a.children (comp i j)⟩

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Bounds

theorem openChild (h : Pf Γ (Child U x) 512) (sz : depth Q ≤ 256)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r c, Pf Δ (.mem r (f U)) 24 → Pf Δ (empty c) 0 →
      Pf Δ (VonNeumannArithmetic.ordered (f x) c r) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 512 d+170) := by
  refine pad (openOne (e:=d+110) h (of_decide_eq_true rfl) sz ?_) (by omega)
  intro Ξ i w
  have j := w.right (of_decide_eq_true rfl)
  have l := w.left (of_decide_eq_true rfl)
  refine pad (openOne (e:=d+54) (q:=rename Fin.succ Q) j (of_decide_eq_true rfl)
    ((GraphKit.depth_rename ..).le.trans sz) ?_) (by omega)
  intro Θ u a
  have r : Pf Θ (VonNeumannArithmetic.ordered x.succ.succ 0 1) 24 :=
    a.right (of_decide_eq_true rfl)
  let P := empty (0 : Fin (n+2))
  let R := VonNeumannArithmetic.ordered x.succ.succ 0 1
  have v := Force.addContext Θ P
  have s := Force.addContext (P::Θ) R
  have b := body (comp i (comp u (comp v s))) 1 0
    (carry (comp u (comp v s)) l) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad ((b.inlineProof (Order.extra P r)).inlineProof (a.left (of_decide_eq_true rfl))) (by omega)

end Bounds
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
