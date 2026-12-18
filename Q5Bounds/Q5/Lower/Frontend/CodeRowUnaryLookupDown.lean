import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRules

/-! # Opening a justified row on a stack -/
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

open Prepared (shiftSlots telescope)
open Source.Forcing.Decoder (four)
open private HistoryAgreement.Graph.equalPair
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph

theorem replacePair (E : AddSeed.Env Γ) {s' a' : Fin n}
    (o : Pf Γ (ordered s a p) 24) (o' : Pf Γ (ordered s' a' p) 24)
    (x y : Fin n) (P : HF.Formula 4) (sz : depth P ≤ 500) :
    Pf Γ (.imp (rename (four x y s a) P) (rename (four x y s' a') P)) 7500 := by
  have h := HistoryAgreement.Graph.equalPair E o o'
  have l := h.left (of_decide_eq_true rfl)
  have r := h.right (of_decide_eq_true rfl)
  have q := E.toEqEnv
  have idt (w : Fin n) : Pf Γ (.eq w w) 529 :=
    pad (Order.AtRank.refl (by decide) q w) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (four x y s a) (four x y s' a') 529 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨idt x,idt x⟩
    · exact ⟨idt y,idt y⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) q l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) q r⟩
  exact pad (Order.AtRank.congr q P (by unfold Strong.K; omega) _ _ m (by decide)) (by omega)

theorem openDown (w : Pf Γ (down g x s a) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h t, Pf Δ (ordered h t (f s)) 24 →
      Pf Δ (view (f g) (f x) (f a) h t) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max e (d+96)+3) := by
  let u := shiftSlots n 2
  let Q := andF (ordered 1 0 (u s)) (view (u g) (u x) (u a) 1 0)
  let Θ := Q :: Γ.map (rename u)
  have h : Force.extend u Γ Θ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have a : Pf Θ Q 0 := get List.mem_cons_self
  have c : price Q ≤ Strong.K := fit (by unfold Q; lookupSize)
  have v := body h 1 0 (a.left c) (a.right c)
  have b : Pf Γ (telescope n 2 Q) e := w
  exact Prepared.openBlock b v (room (by rw [Prepared.telescopeDepth]; unfold Q; lookupSize))
    (room (size.trans (by decide)))

theorem unpackTail (w : Pf Γ (tail g a t) e) (size : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (next (f a) b) 24 →
      Pf Δ (entry (f g) (f t) b) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max e d + 48) := by
  let Q := andF (next a.succ 0) (entry g.succ t.succ 0)
  have y : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have c : price Q ≤ Strong.K := fit (by unfold Q; lookupSize)
  exact w.exE (q:=P) (body (Strong.bind Γ Q) 0 (y.left c) (y.right c))
    (room (by lookupSize)) (room (size.trans (by decide)))

theorem pairIntro (o : Pf Γ (ordered h t s) 24) : Pf Γ (pair s) 48 := by
  apply Fits.some h _ (by lookupSize)
  rw [Line.rename_ex]
  apply Fits.some t
  simp only [Order.renameOrdered]
  exact done o

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
