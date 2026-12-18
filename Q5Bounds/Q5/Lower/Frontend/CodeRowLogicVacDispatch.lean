import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDirectory

/-! # The two ways to close a formula comparison at a table address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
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

open Logic.Vac (deleted deletedSize deletedMap Filtered Deleted)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open MP.Witness.Reach.Pure (Mod Div)
open Strong (room)
open GraphKit (depth_rename)
variable {erase insert : Bool}
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

theorem entryTerm (src : Pf Γ (row insert false U T D x z a b) d) :
    Pf Γ (entry erase insert false U T D x p c z a b) d := by
  cases erase <;> exact src

theorem Directory.noTag (table : Directory Γ erase insert U T D x p c l M v)
    (C : MP.Context Γ U)
    (nk : k ≠ 7) (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t r a) 0) (src : Pf Γ (row insert true U T D x z a b) d) :
    Pf Γ (entry erase insert true U T D x p c z a b) (max d (2^225)+100) := by
  cases erase
  · exact pad src (by omega)
  · obtain ⟨rfl,_,path⟩ := table
    have ok := path.noTag (z:=z) (b:=b) C nk hk tag outer
    have s := fit ((entrySize true false true U T D x p c z a b).trans (by decide))
    exact pad (src.andI ok s) (by omega)

variable {i' j' t' r' : Fin n} {h' : Nat}

theorem Directory.binary (table : Directory Γ erase insert U T D x p c l M v)
    (C : MP.Context Γ U)
    (outer : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (outer' : Pf Γ (pairF t' r' b) 0) (inner' : Pf Γ (pairF i' j' r') 0)
    (left : Pf Γ (entry erase insert true U T D x p c z i i') d)
    (right : Pf Γ (entry erase insert true U T D x p c z j j') d)
    (src : Pf Γ (row insert true U T D x z a b) h') :
    Pf Γ (entry erase insert true U T D x p c z a b) (max h' (max d (2^225))+4200) := by
  cases erase
  · exact pad src (by omega)
  · obtain ⟨rfl,_,path⟩ := table
    have ok := path.binary C outer inner outer' inner'
      (entryRow left) (entryRow right) (entryDeleted left) (entryDeleted right)
    have s := fit ((entrySize true false true U T D x p c z a b).trans (by decide))
    exact pad (src.andI ok s) (by omega)

theorem entryDeny (E : Order.EqEnv Γ)
    (src : Pf Γ (entry true false true U T D x p c x p p) d) :
    Pf Γ .bot (d+124) :=
  Logic.Vac.deleted.missing E (entryDeleted src)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
