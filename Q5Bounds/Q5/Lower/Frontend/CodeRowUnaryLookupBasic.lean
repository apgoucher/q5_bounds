import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupAssemble

/-! # Looking up a variable at the bottom of a stack -/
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

open MP.Witness.Reach (Base)
open GuardRewrite (Bi)

private theorem atBase (no : Pf Γ ((pair s).imp .bot) 0)
    (w : Pf Γ (reason g x s a) 0) : Pf Γ (entry s a x) 524 := by
  refine casesAt (d:=500) (P:=base x s a) (R:=down g x s a)
    w (by lookupSize) (of_decide_eq_true rfl) ?_ ?_
  · have r : Pf (base x s a :: Γ) (base x s a) 0 := get List.mem_cons_self
    exact pad (r.right (of_decide_eq_true rfl)) (by decide)
  · let D := down g x s a
    have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    refine pad (openDown (d:=256) (P:=entry s a x) t (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f i h y l _
    have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i (extra D no)
    have b := ap u (pairIntro l)
    rw [Order.renameEntry]
    exact (extra ((entry (f s) (f a) (f x)).imp .bot) b).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

private theorem atRaw (no : Pf Γ ((pair s).imp .bot) 0)
    (w : Pf Γ (raw s a x) 0) : Pf Γ (entry s a x) 1000 := by
  refine pad (openAt (P:=entry s a x) (d:=800) w (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i g h y
  let R := reason g (f x) (f s) (f a)
  have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i no
  have v := atBase (g:=g) (x:=f x) (a:=f a) (extra R u) (get List.mem_cons_self)
  rw [Order.renameEntry]
  exact pad (v.inlineProof (read h y)) (by decide)

theorem basic (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (no : Pf Γ ((pair s).imp .bot) 0) (a x : Fin n) :
    Bi Γ (raw s a x) (entry s a x) Strong.K (2^228) := by
  let P := raw s a x
  let Q := entry s a x
  apply Bi.ofProofs
  · have l := atRaw (a:=a) (x:=x) (extra P no) (get List.mem_cons_self)
    unfold P at l
    exact l.impI.enlarge (max_le le_rfl (fit (by lookupSize))) (by decide)
  · have t : Pf (Q :: Γ) P 21000 := by
      refine blank (A.map (Force.addContext Γ Q)) (.tail _ paid) s a x ?_
      intro m Δ f i g
      have u : Pf Δ ((pair (f s)).imp .bot) 0 := carry i (extra Q no)
      have z : Pf Δ (entry (f s) (f a) (f x)) 0 :=
        carry i (get (p:=Q) List.mem_cons_self)
      exact pad (Fits.left _ ((done u).and (done z)) (by lookupSize)) (by decide)
    unfold P Q at t
    exact t.impI.enlarge (max_le le_rfl (fit (by lookupSize))) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
