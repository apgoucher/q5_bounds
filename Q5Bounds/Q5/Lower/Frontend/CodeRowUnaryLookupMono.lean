import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend

/-! # Extending the history of a variable lookup

In a tail step the justification cites a particular entry of the graph.
That entry is still present when adjoining another ordered pair. All
other justifications are independent of the graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)

private theorem keepTail (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (tail g a t) 0) :
    Pf Γ (tail v a t) 206 := by
  refine unpackTail (P:=tail v a t) (d:=158) w (by lookupSize) ?_
  intro m Δ f i b q z
  have l := carry i k
  rw [insertMap] at l
  rw [tailMap]
  apply Fits.some b _ (by lookupSize)
  rw [Line.rename_and,nextMap,Order.renameEntry]
  exact (done q).and (done (retain l z))

private theorem keepView (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (view g x a h t) 24) :
    Pf Γ (view v x a h t) 300 := by
  let B := view g x a h t
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=view v x a h t) (P:=head x a h) (R:=tail g a t)
    (d:=220) z (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have u := keepTail (a:=a) (t:=t) (extra _ (extra B k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) (by lookupSize)) (by decide)

private theorem keepDown (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (down g x s a) 0) :
    Pf Γ (down v x s a) 447 := by
  refine openDown (d:=348) (P:=down v x s a) w (by lookupSize) ?_
  intro m Δ f e h t o u
  have l := carry e k
  rw [insertMap] at l
  rw [downMap]
  exact downIntro o (keepView l u)

theorem keep (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (reason g x s a) d) :
    Pf Γ (reason v x s a) (d+500) := by
  let B := reason g x s a
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=reason v x s a) (P:=base x s a) (R:=down g x s a)
    (d:=476) z (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by omega)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have u := keepDown (x:=x) (s:=s) (a:=a) (extra _ (extra B k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) (by lookupSize)) (by decide)

theorem adjoin (E : AddSeed.Env Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (u : Pf Γ (history g x) 3000) (r : Pf Γ (reason g x s a) 3000) :
    Pf Γ (raw s a x) 20000 := by
  refine extendGraph (P:=raw s a x) (d:=10000) paid E g s a (by lookupSize) ?_
  intro m Δ f i p v o k
  have z := carry i r
  rw [reasonMap] at z
  have y := pad (keep k z) (show 3000+500 ≤ 4000 by decide)
  have h : Pf Δ (history v (f x)) 9010 := by
    apply historyIntro
    intro j Θ l w b t ent
    have kk := carry w k
    rw [insertMap] at kk
    have oo := carry w o
    rw [Order.renameOrdered] at oo
    have yy := carry w y
    rw [reasonMap] at yy
    refine select (envMap E (Force.comp i w)) kk oo yy ?_ b t ent
    intro q Λ r e z s' h
    have y' := carry (Force.comp i (Force.comp w e)) u
    rw [historyMap] at y'
    have k' := carry e kk
    rw [insertMap] at k'
    exact pad (keep k' (read y' h)) (by decide)
  rw [rawMap]
  exact pad (write h (newest (envMap E i).toEqEnv k o)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
