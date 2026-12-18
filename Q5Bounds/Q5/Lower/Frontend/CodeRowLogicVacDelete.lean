import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode

/-! # Projecting failure at a vacuous implication's child to the root

Remove the zero-depth comparison of each strict ancestor with itself.
There are at most two such ancestors. A non-binary rule cannot produce
either deleted comparison. An implication rule generating one of them
would need the next comparison on the path as a premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

def clash (z a b e p : Fin n) : HF.Formula n :=
  .imp (.eq z e) (.imp (.eq a p) (.imp (.eq b p) .bot))

def deleted (z a b e p c : Fin n) : HF.Formula n :=
  andF (clash z a b e p) (clash z a b e c)

theorem deletedMap (g : Fin n → Fin m) :
    rename g (deleted z a b e p c) = deleted (g z) (g a) (g b) (g e) (g p) (g c) := rfl

theorem deletedSize (z a b e p c : Fin n) : depth (deleted z a b e p c) ≤ 12 :=
  of_decide_eq_true rfl

theorem deleted.missing (E : Order.EqEnv Γ) (h : Pf Γ (deleted e p p e p c) d) :
    Pf Γ .bot (d+100) := by
  have a := Order.AtRank.refl (k:=Strong.K) (by decide) E e
  have b := Order.AtRank.refl (k:=Strong.K) (by decide) E p
  exact pad (ap (ap (ap (h.left (of_decide_eq_true rfl)) a) b) b) (by omega)

open private shiftImp from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable

def Absent (Γ : List (HF.Formula n)) (U T D e c x : Fin n) :=
  x = c ∨ Pf Γ ((row false true U T D e e x x).imp .bot) 0

def Block (Γ : List (HF.Formula n)) (U T D e c p : Fin n) :=
  ∃ x y, Imp Γ p x y ∧ (Absent Γ U T D e c x ∨ Absent Γ U T D e c y)

structure Deleted (Γ : List (HF.Formula n)) (e p c U T D : Fin n) : Prop where
  root : Block Γ U T D e c p
  other : Block Γ U T D e c c

theorem Position.deletions (h : Position Γ k p x)
    (no : Pf Γ ((row false true U T D e e x x).imp .bot) 0) :
    ∃ c, Deleted Γ e p c U T D := by
  unfold Position at h
  split at h
  · obtain ⟨y,q⟩ := h
    have j : Block Γ U T D e p p := ⟨x,y,q,.inl (.inr no)⟩
    exact ⟨p,j,j⟩
  · obtain ⟨b,c,w,l,r⟩ := h
    exact ⟨c,⟨b,c,l,.inr (.inl rfl)⟩,⟨w,x,r,.inr (.inr no)⟩⟩

theorem Absent.map (h : Absent Γ U T D e c x) (ext : Force.extend g Γ Δ) :
    Absent Δ (g U) (g T) (g D) (g e) (g c) (g x) := by
  rcases h with rfl|no
  · exact .inl rfl
  · right
    have a := carry ext no
    rw [rename,rowMap,rename] at a
    exact a

theorem Block.map (h : Block Γ U T D e c p) (ext : Force.extend g Γ Δ) :
    Block Δ (g U) (g T) (g D) (g e) (g c) (g p) := by
  obtain ⟨x,y,i,t⟩ := h
  exact ⟨g x,g y,shiftImp ext i,t.imp (·.map ext) (·.map ext)⟩

theorem Deleted.map (h : Deleted Γ e p c U T D) (ext : Force.extend g Γ Δ) :
    Deleted Δ (g e) (g p) (g c) (g U) (g T) (g D) :=
  ⟨h.root.map ext, h.other.map ext⟩

theorem Absent.reject (h : Absent Γ U T D e c x) (C : MP.Context Γ U)
    (ze : Pf Γ (.eq z e) 0) (ax : Pf Γ (.eq a x) (2^225))
    (bx : Pf Γ (.eq b x) (2^225)) (rd : Pf Γ (row false true U T D e z a b) d)
    (ok : Pf Γ (deleted z a b e p c) d) :
    Pf Γ .bot (max d (2^225)+4000) := by
  rcases h with rfl|no
  · exact pad (ap (ap (ap (ok.right (of_decide_eq_true rfl)) ze) ax) bx) (by omega)
  · exact pad (ap no (changeRow C rd (pad ze (by decide)) ax bx)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
