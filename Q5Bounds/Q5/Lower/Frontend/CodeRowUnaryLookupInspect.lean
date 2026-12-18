import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupDown

/-! # Reading the top justification of a lookup

The pair supplied by the row identifies the head and tail of the actual
assignment. If the justification uses the tail, the same history certifies
the requested lookup there.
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

theorem envMap (E : AddSeed.Env Γ) (i : Force.extend f Γ Δ) : AddSeed.Env Δ :=
  ⟨E.toEqEnv.map i, DecoderArithmetic.Values.closedMap i E.ext,
    DecoderArithmetic.Values.closedMap i E.pair⟩

private theorem outTail (u : Pf Γ (history g x) 24) (w : Pf Γ (tail g a t) 0) :
    Pf Γ (tailOut x a t) 144 := by
  refine unpackTail (P:=tailOut x a t) (d:=96) w (by lookupSize) ?_
  intro m Δ f i b p q
  have v := carry i u
  rw [historyMap] at v
  rw [tailOutMap]
  apply Fits.some b _ (by lookupSize)
  rw [Line.rename_and,nextMap,rawMap]
  exact (done p).and (done (write v q))

private theorem out (u : Pf Γ (history g x) 24) (w : Pf Γ (view g x a h t) 24) :
    Pf Γ (response x a h t) 256 := by
  let B := view g x a h t
  have k : Pf (B :: Γ) B 0 := get List.mem_cons_self
  refine pad ((casesAt (Q:=response x a h t) (P:=head x a h) (R:=tail g a t)
    (d:=180) k (by lookupSize) (room (by lookupSize)) ?_ ?_).inlineProof w) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) (by lookupSize)) (by decide)
  · have v := outTail (a:=a) (t:=t) (extra _ (extra B u)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done v) (by lookupSize)) (by decide)

private theorem assembled (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (u : Pf Γ (history g x) 24) (z : Pf Γ (down g x s a) 0) :
    Pf Γ (response x a h t) 9000 := by
  refine pad (openDown (d:=8000) (P:=response x a h t) z (by lookupSize) ?_) (by decide)
  intro m Δ f e h' t' p y
  have u' := carry e u
  rw [historyMap] at u'
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have k := replacePair (envMap E e) p o' (f x) (f a) (response 0 1 2 3) (by lookupSize)
  rw [responseMap,responseMap] at k
  rw [responseMap]
  exact pad (ap k (out u' y)) (by decide)

private theorem atReason (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (u : Pf Γ (history g x) 24) (z : Pf Γ (reason g x s a) 0) :
    Pf Γ (response x a h t) 9024 := by
  refine casesAt (d:=9000) (P:=base x s a) (R:=down g x s a)
    z (by lookupSize) (room (by lookupSize)) ?_ ?_
  · have v : Pf (base x s a :: Γ) (base x s a) 0 := get List.mem_cons_self
    have no := ap (v.left (fit (by lookupSize))) (extra _ (pairIntro o))
    let R := response x a h t
    have p := (extra (R.imp .bot) no).impI.classical
    exact p.enlarge (by unfold R; simp only [price,Strong.K]; lookupSize) (by decide)
  · let D := down g x s a
    exact assembled (a:=a) (E.push D) (extra D o) (extra D u) (get List.mem_cons_self)

theorem inspect (E : AddSeed.Env Γ) (o : Pf Γ (ordered h t s) 24)
    (r : Pf Γ (raw s a x) 0) : Pf Γ (response x a h t) 60000 := by
  refine pad (openAt (d:=10000) (P:=response x a h t) r (by lookupSize) ?_) (by decide)
  intro m Δ f i g u w
  have k := carry i o
  rw [Order.renameOrdered] at k
  let R := reason g (f x) (f s) (f a)
  have v := atReason (a:=f a) ((envMap E i).push R) (extra R k) (extra R u)
    (get List.mem_cons_self)
  rw [responseMap]
  exact pad (v.inlineProof (read u w)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
