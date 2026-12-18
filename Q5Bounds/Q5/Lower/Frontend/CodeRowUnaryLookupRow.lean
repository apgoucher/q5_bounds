import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert

/-! # An exact row specification for the graph after an adjunction -/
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
open private HistoryAgreement.Graph.equalPair
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph

private theorem split (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) (b h : Fin n) (z : Pf Γ (entry v b h) 0) :
    Pf Γ (orF (entry g b h) (andF (.eq b s) (.eq h a))) 3000 := by
  refine pad (openEntry (d:=2700) (P:=orF (entry g b h) (andF (.eq b s) (.eq h a)))
    z (by lookupSize) ?_) (by decide)
  intro m Δ f e l q mem
  have gate := member (v:=f v) (g:=f g) (p:=f p) (carry e k) l
  let D := orF (.mem l (f g)) (.eq l (f p))
  have test : Pf Δ D 27 := ap (gate.left (of_decide_eq_true rfl)) mem
  let R := orF (entry (f g) (f b) (f h)) (andF (.eq (f b) (f s)) (.eq (f h) (f a)))
  rw [Line.rename_or,Order.renameEntry,Line.rename_and,rename,rename]
  refine pad ((casesAt (P:=.mem l (f g)) (R:=.eq l (f p)) (Q:=R)
    (d:=2500) (get (Γ:=D :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof test) (by decide)
  · let B := HF.Formula.mem l (f g)
    have t := entryI (g:=f g) (extra B (extra D q)) (get (d:=0) List.mem_cons_self)
    exact pad (Fits.left _ (done t) (of_decide_eq_true rfl)) (by decide)
  · let B := HF.Formula.eq l (f p)
    let Θ := B :: D :: Δ
    have env := ((envMap E e).push D).push B
    have u : Pf Θ (ordered (f b) (f h) (f p)) 850 :=
      Rejection.Term.shiftInner env (get List.mem_cons_self) (extra B (extra D q))
    let F := ordered (f b) (f h) (f p)
    have a' := carry e o
    rw [Order.renameOrdered] at a'
    have c := HistoryAgreement.Graph.equalPair (b:=f b) (y:=f h) (env.push F) (get List.mem_cons_self)
      (pad (extra F (extra B (extra D a'))) (by decide))
    exact pad (Fits.right _ (done (c.inlineProof u)) (of_decide_eq_true rfl)) (by decide)

private theorem byEquality (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0)
    (u : Pf Γ (andF (.eq b s) (.eq h a)) 0) : Pf Γ (entry v b h) 512 := by
  have l := u.left (of_decide_eq_true rfl)
  have r := u.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have e := pad (Order.AtRank.refl (k:=Strong.K) (by decide) q v) (by decide : 2 ≤ 29)
  have m : Order.AtRank.Agree Strong.K Γ (three v s a) (three v b h) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨e,e⟩
    · exact ⟨Order.AtRank.symm (by decide) q l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) q r,pad r (by decide)⟩
  have t := Order.AtRank.congr q (entry 0 1 2) (by rw [entryDepth];decide) _ _ m (by decide)
  rw [Order.renameEntry,Order.renameEntry,entryDepth] at t
  exact pad (ap t (newest q k o)) (by decide)

theorem row (E : AddSeed.Env Γ) (k : Pf Γ (insertAt g p v) 0)
    (o : Pf Γ (ordered s a p) 0) (b h : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry v b h) (orF (entry g b h) (andF (.eq b s) (.eq h a)))) 9000 := by
  let P := entry v b h
  let R := andF (.eq b s) (.eq h a)
  let Q := orF (entry g b h) R
  have sizeP : depth P = 24 := entryDepth ..
  have sizeQ : depth Q ≤ 30 := by unfold Q R; lookupSize
  have i : Pf Γ (P.imp Q) 3002 :=
    (split (E.push P) (extra P k) (extra P o) b h (get List.mem_cons_self)).impI.enlarge
      (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; rw [depth];omega))) le_rfl
  have rev : Pf (Q :: Γ) P 536 := by
    refine casesAt (Q:=P) (d:=512) (P:=entry g b h) (R:=R) (get List.mem_cons_self)
      (sizeQ.trans (by decide)) (room (sizeP.le.trans (by decide))) ?_ ?_
    · exact pad (retain (a:=h) (s:=b) (extra (entry g b h) (extra Q k)) (get List.mem_cons_self)) (by decide)
    · exact byEquality ((E.push Q).push R) (extra R (extra Q k))
        (extra R (extra Q o)) (get List.mem_cons_self)
  have j : Pf Γ (Q.imp P) 538 := rev.impI.enlarge (max_le le_rfl (fit (by rw [depth];omega))) le_rfl
  have ci : price (andF (P.imp Q) (Q.imp P)) ≤ Strong.K :=
    fit (by simp only [depth_and,depth]; omega)
  exact pad (i.andI j ci) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
