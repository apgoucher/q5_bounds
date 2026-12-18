import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFiltered

/-! # One interface for ordinary and filtered comparison tables

For the term rules there is no difference. At formula addresses the
filtered table also certifies omission of the indicated ancestors.
-/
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
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

def entry (erase insert form : Bool) (U T D x p c z a b : Fin n) :=
  if erase && form then andF (row insert form U T D x z a b) (deleted z a b x p c)
  else row insert form U T D x z a b

theorem entryMap (g : Fin n → Fin m) :
    rename g (entry erase insert form U T D x p c z a b) =
      entry erase insert form (g U) (g T) (g D) (g x) (g p) (g c) (g z) (g a) (g b) := by
  unfold entry
  split
  · rw [Line.rename_and,rowMap,deletedMap]
  · rw [rowMap]

theorem entrySize (erase insert form : Bool) (U T D x p c z a b : Fin n) :
    depth (entry erase insert form U T D x p c z a b) ≤ 201 := by
  have s := rowSize insert form U T D x z a b
  have t := deletedSize z a b x p c
  unfold entry
  split
  · rw [depth_and]; omega
  · omega

theorem entryRow (a₀ : Pf Γ (entry erase insert form U T D x p c z a b) d) :
    Pf Γ (row insert form U T D x z a b) (d+24) := by
  have s := fit ((entrySize erase insert form U T D x p c z a b).trans (by decide))
  unfold entry at s a₀
  split at s <;> rename_i h₀
  · rw [if_pos h₀] at a₀
    exact a₀.left s
  · rw [if_neg h₀] at a₀
    exact pad a₀ (by omega)

theorem entryDeleted (a₀ : Pf Γ (entry true insert true U T D x p c z a b) d) :
    Pf Γ (deleted z a b x p c) (d+24) :=
  a₀.right (fit ((entrySize true insert true U T D x p c z a b).trans (by decide)))

def Directory (Γ : List (HF.Formula n)) (erase insert : Bool) (U T D x p c l M v : Fin n) :=
  if erase then insert = false ∧ Filtered Γ U T D x p c l M v ∧ Deleted Γ x p c U T D
  else Compressed Γ insert U T D x l M v

theorem Directory.plain (table : Compressed Γ insert U T D x l M v) (p c : Fin n) :
    Directory Γ false insert U T D x p c l M v := table

theorem Directory.filtered (table : Filtered Γ U T D x p c l M v)
    (path : Deleted Γ x p c U T D) : Directory Γ true false U T D x p c l M v :=
  ⟨rfl,table,path⟩

theorem Directory.map (table : Directory Γ erase insert U T D x p c l M v)
    (j : Force.extend g Γ Δ) :
    Directory Δ erase insert (g U) (g T) (g D) (g x) (g p) (g c) (g l) (g M) (g v) := by
  cases erase
  · exact Directory.plain (Compressed.map table j) _ _
  · obtain ⟨rfl,t,path⟩ := table
    exact Directory.filtered (t.map j) (path.map j)

theorem Directory.read (table : Directory Γ erase insert U T D x p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (entry erase insert form U T D x p c z a b) (max d 1024+400) := by
  cases erase
  · exact pad (Compressed.read (form:=form) table addr m il src) (by omega)
  · obtain ⟨rfl,t,path⟩ := table
    cases form
    · exact pad (t.read (form:=false) addr m il src) (by omega)
    · have a₀ := t.read (form:=true) addr m il src
      exact pad (a₀.andI (t.valid addr m il src)
        (fit ((entrySize true false true U T D x p c z a b).trans (by decide)))) (by omega)

theorem Directory.write (table : Directory Γ erase insert U T D x p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (entry erase insert form U T D x p c z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3600) := by
  cases erase
  · exact pad (Compressed.write (form:=form) table addr C m il (entryRow src)) (by omega)
  · obtain ⟨rfl,t,path⟩ := table
    cases form
    · exact pad (t.writeTerm addr C m il (entryRow src)) (by omega)
    · exact pad (t.writeForm addr C m il (entryRow src) (entryDeleted src)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
