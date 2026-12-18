import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInspect
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner

/-! # Reading graph entries after one adjunction

The new row can be used directly. An arbitrary entry in the extension
either used the old graph or has both coordinates equal to that row.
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

open private Rejection.Term.shiftInner
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner

theorem openEntry (w : Pf Γ (entry g s a) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p, Pf Δ (ordered (f s) (f a) p) 24 →
      Pf Δ (.mem p (f g)) 24 → Pf Δ (rename f P) d) : Pf Γ P (max e d + 48) := by
  let H := andF (ordered s.succ a.succ 0) (.mem 0 g.succ)
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have k : price H ≤ Strong.K := of_decide_eq_true rfl
  exact w.exE (q:=P) (body (Strong.bind Γ H) 0 (h.left k)
    (h.right k)) (of_decide_eq_true rfl) (room (size.trans (by decide)))

theorem entryI (o : Pf Γ (ordered s a p) d) (w : Pf Γ (.mem p g) e) :
    Pf Γ (entry g s a) (max d e+36) := by
  apply Fits.some p _ (of_decide_eq_true rfl)
  rw [Line.rename_and,Order.renameOrdered,rename]
  exact (done o).and (done w)

theorem member (k : Pf Γ (insertAt g p v) 0) (l : Fin n) :
    Pf Γ (DecoderLookup.iffF (.mem l v) (orF (.mem l g) (.eq l p))) 2 :=
  (k.allE l).enlarge (of_decide_eq_true rfl) le_rfl

theorem newest (E : Order.EqEnv Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) : Pf Γ (entry v s a) 63 := by
  have l : Pf Γ (orF (.mem p g) (.eq p p)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) E p)) (of_decide_eq_true rfl)
  exact entryI o (ap ((member k p).right (of_decide_eq_true rfl)) l)

theorem retain (k : Pf Γ (insertAt g p v) 0) (w : Pf Γ (entry g s a) 24) :
    Pf Γ (entry v s a) 122 := by
  refine openEntry (d:=74) (P:=entry v s a) w (of_decide_eq_true rfl) ?_
  intro m Δ f e l o h
  have l' : Pf Δ (orF (.mem l (f g)) (.eq l (f p))) 37 :=
    Fits.left _ (done h) (of_decide_eq_true rfl)
  have a := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  rw [Order.renameEntry]
  exact entryI o (ap (a.right (of_decide_eq_true rfl)) l')

theorem select (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0)
    (stored : Pf Γ (reason v x s a) 4000)
    (old : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b h, Pf Δ (entry (f g) b h) 60 →
      Pf Δ (reason (f v) (f x) b h) 4000)
    (b h : Fin n) (z : Pf Γ (entry v b h) 0) : Pf Γ (reason v x b h) 9000 := by
  refine pad (openEntry (d:=8500) (P:=reason v x b h) z (by lookupSize) ?_) (by decide)
  intro m Δ f e l q mem
  have gate := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  let D := orF (.mem l (f g)) (.eq l (f p))
  have test : Pf Δ D 27 := ap (gate.left (of_decide_eq_true rfl)) mem
  have base := Force.comp e (Force.addContext Δ D)
  rw [reasonMap]
  refine pad ((casesAt (P:=.mem l (f g)) (R:=.eq l (f p)) (Q:=reason (f v) (f x) (f b) (f h))
    (d:=8000) (get (Γ:=D :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (room (by lookupSize)) ?_ ?_).inlineProof test) (by decide)
  · let B := HF.Formula.mem l (f g)
    have j := Force.comp base (Force.addContext (D :: Δ) B)
    exact pad (old j (f b) (f h) (entryI (extra B (extra D q))
      (get (d:=0) List.mem_cons_self))) (by decide)
  · let B := HF.Formula.eq l (f p)
    let Θ := B :: D :: Δ
    have j := Force.comp base (Force.addContext (D :: Δ) B)
    have env := envMap E j
    have u : Pf Θ (ordered (f b) (f h) (f p)) 850 :=
      Rejection.Term.shiftInner env (get List.mem_cons_self) (extra B (extra D q))
    let F := ordered (f b) (f h) (f p)
    have a := carry e o
    rw [Order.renameOrdered] at a
    have cert := carry e stored
    rw [reasonMap] at cert
    have c := replacePair (s':=f b) (a':=f h) (env.push F)
      (pad (extra F (extra B (extra D a))) (by decide)) (get List.mem_cons_self)
      (f v) (f x) (reason 0 1 2 3) (by lookupSize)
    rw [reasonMap,reasonMap] at c
    have rr := ap c (extra F (extra B (extra D cert)))
    exact (u.cut rr).enlarge (max_le (max_le le_rfl (fit (by lookupSize))) le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
