import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupMono

/-! # Certifying the head and tail branches of variable lookup -/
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

private theorem vacant (x : Fin n) (v : Pf Γ (empty g) 24) :
    Pf Γ (history g x) 3000 := by
  refine historyIntro (d:=2990) g x ?_
  intro m Δ f e b t w
  refine pad (openEntry (P:=reason (f g) (f x) b t) (d:=60) w (by lookupSize) ?_) (by decide)
  intro j Θ u z q _ k
  have h : Pf Θ (empty (u (f g))) 24 := carry (Force.comp e z) v
  have r : Pf Θ ((HF.Formula.mem q (u (f g))).imp .bot) 26 :=
    (h.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  rw [reasonMap]
  let B := reason (u (f g)) (u (f x)) (u b) (u t)
  have c := (extra (B.imp .bot) (ap r k)).impI.classical
  apply c.enlarge _ (by decide)
  unfold B
  simp only [price,Strong.K]
  lookupSize

theorem blank (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ) (s a x : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ g, Pf Δ (reason g (f x) (f s) (f a)) 3000) :
    Pf Γ (raw s a x) 21000 := by
  have z := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have h := adjoin (envMap A.facts.data.basis.env i) (DecoderArithmetic.Values.closedMap i paid)
    (vacant (g:=0) x.succ (t.right (of_decide_eq_true rfl))) (body i 0)
  refine pad (z.exE (q:=raw s a x) (e:=20000) ?_
    (of_decide_eq_true rfl) (room (by lookupSize))) (by decide)
  rw [rawMap]
  exact h

private theorem fromHead (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (z : Pf Γ (head x a h) 0) :
    Pf Γ (raw s a x) 21000 := by
  refine blank A paid s a x ?_
  intro m Δ f i g
  have y := carry i z
  rw [headMap] at y
  have w := carry i o
  rw [Order.renameOrdered] at w
  have u : Pf Δ (view g (f x) (f a) (f h) (f t)) 13 :=
    Fits.left _ (done y) (by lookupSize)
  exact pad (Fits.right _ (done (downIntro w u)) (by lookupSize)) (by decide)

private theorem fromNext (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (v : Pf Γ (next a b) 24) (w : Pf Γ (raw t b x) 24) :
    Pf Γ (raw s a x) 20048 := by
  refine openAt (d:=20000) (P:=raw s a x) w (by lookupSize) ?_
  intro m Δ f i g u e
  have q := carry i o
  rw [Order.renameOrdered] at q
  have r := carry i v
  rw [nextMap] at r
  have t' : Pf Δ (tail g (f a) (f t)) 60 := by
    apply Fits.some (f b) _ (by lookupSize)
    rw [Line.rename_and,nextMap,Order.renameEntry]
    exact (done r).and (done e)
  have y : Pf Δ (view g (f x) (f a) (f h) (f t)) 62 :=
    Fits.right _ (done t') (by lookupSize)
  rw [rawMap]
  exact adjoin (envMap A.facts.data.basis.env i) (DecoderArithmetic.Values.closedMap i paid)
    (pad u (by decide)) (pad (Fits.right _ (done (downIntro q y)) (by lookupSize)) (by decide))

private theorem fromTail (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw s a x) 21000 := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have i := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have q := carry i o
  rw [Order.renameOrdered] at q
  refine pad (z.exE (q:=raw s a x) (e:=20048) ?_
    (room (by lookupSize)) (room (by lookupSize))) (by decide)
  rw [rawMap]
  exact fromNext (a:=a.succ) (b:=0) (A.map i) (DecoderArithmetic.Values.closedMap i paid)
    q (y.left c) (y.right c)

theorem assemble (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw s a x) 90000 := by
  refine pad (casesAt (P:=head x a h) (R:=tailOut x a t) (d:=21000)
    (Q:=raw s a x) r (by lookupSize) (room (by lookupSize)) ?_ ?_) (by decide)
  · let B := head x a h
    exact fromHead (A.map (Force.addContext Γ B)) (.tail _ paid)
      (extra B o) (get List.mem_cons_self)
  · let B := tailOut x a t
    exact fromTail (A.map (Force.addContext Γ B)) (.tail _ paid)
      (extra B o) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
