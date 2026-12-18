import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases

/-! # Using and constructing lookup histories -/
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

theorem firstDepth (a : Fin n) : depth (first a) = depth (first (0 : Fin 1)) := by
  rw [first,depth_rename,first,depth_rename]

theorem nextDepth (a b : Fin n) : depth (next a b) = depth (next (0 : Fin 1) 0) := by
  rw [next,depth_rename,next,depth_rename]

theorem orDepth (P Q : HF.Formula n) : depth (orF P Q) = max (depth (P.imp .bot)) (depth Q) + 1 := rfl

macro "lookupSize" : tactic =>
  `(tactic| (simp only [proofAt,history,reason,base,down,view,head,tail,response,tailOut,
    pair,orDepth,depth_and,depth_ex,depth_rename,entryDepth,orderedDepth,rawDepth,depth,
    firstDepth,nextDepth]; decide +kernel))

theorem write (u : Pf Γ (history g x) d) (m : Pf Γ (entry g s a) e) :
    Pf Γ (raw s a x) (max e d + 36) := by
  rw [rawEq]
  refine Deriv.exI g ?_ (fit (by lookupSize))
  rw [proofMap]
  exact m.andI u (fit (by lookupSize))

theorem read (u : Pf Γ (history g x) d) (m : Pf Γ (entry g s a) e) :
    Pf Γ (reason g x s a) (max (d+4) e+1) := by
  have h : price (history g x) ≤ Strong.K := fit (by lookupSize)
  have k := (u.allE s).enlarge (max_le le_rfl h) le_rfl
  rw [rename,rename,Order.renameEntry,reasonMap] at k
  have a' := (k.allE a).enlarge (max_le le_rfl (fit (by lookupSize))) le_rfl
  rw [rename,Order.renameEntry,reasonMap] at a'
  exact ap a' m

theorem openAt (v : Pf Γ (raw s a x) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ g, Pf Δ (history g (f x)) 24 →
      Pf Δ (entry g (f s) (f a)) 24 → Pf Δ (rename f P) d) : Pf Γ P (max e d + 48) := by
  rw [rawEq] at v
  let H := proofAt 0 x.succ s.succ a.succ
  have h : Pf (H :: Γ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have k : price H ≤ Strong.K := fit (by unfold H; lookupSize)
  exact v.exE (q:=P) (body (Strong.bind Γ H) 0 (h.right k) (h.left k))
    (room (by lookupSize)) (room (size.trans (by decide)))

theorem downIntro (o : Pf Γ (ordered h t s) d) (v : Pf Γ (view g x a h t) e) :
    Pf Γ (down g x s a) (max d e + 48) := by
  apply Fits.some h _ (by lookupSize)
  rw [Line.rename_ex]
  apply Fits.some t
  simp only [Line.rename_and,Order.renameOrdered,viewMap]
  exact (done o).and (done v)

theorem historyIntro (g x : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s a, Pf Δ (entry (f g) s a) 0 →
      Pf Δ (reason (f g) (f x) s a) d) : Pf Γ (history g x) (d+10) := by
  let P := entry g.succ.succ 1 0
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ
      (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => by
      rw [← Line.rename_comp]
      exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))
  have v := body i 1 0 (get List.mem_cons_self)
  unfold P at v
  exact (done v).imp.all.all (by lookupSize)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
