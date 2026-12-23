import Q5Bounds.Q5.Lower.SubstSyntax

/-! # Numerical translation rules for the unary Hilbert inferences

Generalisation changes the newest free variable into a bound one at
the traversal depth. Strengthening compares the conclusion with its
weakened copy in the premise. A free substitution traverses a coded
list of open terms with one field for each premise variable.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open VariableSubstitution (liftBound weakenBound boundId freeId)
open Inst
open private Rigid Rigid.free rigid index_lt Fits Fits.mk Fits.forms Fits.readForm from Q5Bounds.Q5.Lower.SubstSyntax

inductive Entry : Nat → Nat → Nat → Prop
  | head {x s} : Entry (join 1 (join x s)) 0 x
  | tail {x s i y} (h : Entry s i y) : Entry (join 1 (join x s)) (i+1) y

inductive Scoped (f : Nat) : Nat → Prop
  | free {i} (lt : i < f) : Scoped f (join 1 i)
  | app {x} (h : Scoped f x) : Scoped f (join 2 (join x 0))

inductive ArrayOf (f : Nat) : Nat → Nat → Prop
  | empty : ArrayOf f 0 0
  | cons {n s x} (h : Scoped f x) (r : ArrayOf f n s) : ArrayOf f (n+1) (join 1 (join x s))

inductive Image : Nat → Nat → Nat → Nat → Nat → Prop
  | top {s d} : Image 29 s d 0 (join 0 d)
  | drop {s d i} : Image 29 s d (i+1) (join 1 i)
  | push {s d i} : Image 30 s d i (join 1 (i+1))
  | get {s d i y} (h : Entry s i y) : Image 31 s d i y

def Terms (f k₀ s d x y : Nat) : Prop := ∃ c, Cert.MappedTerms (Image k₀ s) f 0 d x y c
def Forms (f k₀ s d x y : Nat) : Prop := ∃ c, Cert.MappedForms (Image k₀ s) f 0 d x y c

variable {B C F G : SortContext lang} {s : lang.SortSymbol} {k₀ v d i x y : Nat}

theorem Entry.unique (a : Entry v i x) (b : Entry v i y) : x = y := by
  induction a generalizing y with
  | @head x s =>
    generalize e : join 1 (join x s) = j at b
    cases b
    exact (join_eq.mp (join_eq.mp e).2).1
  | @tail x s i z _ ih =>
    generalize e : join 1 (join x s) = j at b
    cases b with
    | tail h =>
      obtain ⟨_,rfl⟩ := join_eq.mp (join_eq.mp e).2
      exact ih h

theorem Image.unique (a : Image k₀ v d i x) (b : Image k₀ v d i y) : x = y := by
  cases a <;> cases b <;> first | rfl | exact Entry.unique (by assumption) (by assumption)

private theorem entry (σ : VariableSubstitution lang F [] G) (i : Variable F s) :
    Entry (LineCode.subst σ) i.index (term (σ i)) := by
  induction i with
  | here => rw [LineCode.subst]; exact .head
  | there i ih =>
    rw [LineCode.subst]
    exact .tail (ih (fun j => σ (.there j)))

private theorem scope (a : OpenTerm lang F ()) : Scoped F.length (term a) := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact .free (index_lt i)
  | .app () (.cons x .nil) => exact .app (scope x)
termination_by termSize a
decreasing_by simp [termSize,argsSize]

theorem array_of (σ : VariableSubstitution lang F [] G) :
    ArrayOf G.length F.length (LineCode.subst σ) := by
  induction F with
  | nil => exact .empty
  | cons s F ih =>
    rw [LineCode.subst]
    exact .cons (scope (σ .here)) (ih (fun j => σ (.there j)))

theorem from_array (a : ArrayOf G.length F.length v) :
    ∃ σ : VariableSubstitution lang F [] G, LineCode.subst σ = v := by
  have read {i} (s : Scoped G.length i) : ∃ x : OpenTerm lang G (), term x = i := by
    apply Inst.term_iff.mp
    induction s with
    | free lt => exact ⟨_,.free lt rfl⟩
    | app _ ih =>
      obtain ⟨_,e⟩ := ih
      exact ⟨_,.app e⟩
  induction F generalizing v with
  | nil => cases a; exact ⟨(fun i => nomatch i),rfl⟩
  | cons s F ih =>
    cases a with
    | cons p r =>
      obtain ⟨t,rfl⟩ := read p
      obtain ⟨σ,rfl⟩ := ih r
      refine ⟨VariableSubstitution.cons t σ,?_⟩
      rw [LineCode.subst]
      rfl

private theorem mapped {β : VariableSubstitution lang [] C G} {σ : VariableSubstitution lang F C G}
    (h : ∀ i : Variable F (),
      (Rigid (σ i) ∧ ∀ e, Image k₀ v e i.index (term (σ i))) ∨
      ∃ j, σ i = .bvar j ∧ j.index = 0 ∧ ∀ e, Image k₀ v e i.index (join 0 e))
    (p : OpenFormula lang F) :
    Forms F.length k₀ v 0 (formula p) y ↔ formula (p.substituteMapped β σ) = y := by
  have fit := Fits.mk (I := Image k₀ v) (t := 0) (d := 0) (β := β) (σ := σ) Image.unique (fun _ lt => by omega) (fun nz => (nz rfl).elim) (fun i => nomatch i) h
  constructor
  · rintro ⟨_,r⟩
    obtain ⟨a,e,b⟩ := Fits.readForm fit r
    rw [LineCode.formula_injective e] at b
    exact b
  · rintro rfl
    exact Fits.forms fit p

theorem generalize_iff (a : OpenFormula lang (() :: F)) :
    Forms (F.length+1) 29 0 0 (formula a) y ↔ formula a.abstractFreeTop = y := by
  apply mapped (β := VariableSubstitution.abstractBound (σ := lang) (bound := []) ())
    (σ := VariableSubstitution.abstractFreeTop)
  intro i
  cases i with
  | here => exact .inr ⟨.here,rfl,rfl,fun _ => .top⟩
  | there i => exact .inl ⟨Rigid.free i,fun _ => .drop⟩

theorem strengthen_iff (a : OpenFormula lang F) :
    Forms F.length 30 0 0 (formula a) y ↔ formula (a.weakenFree ()) = y := by
  have e : a.weakenFree () = a.substituteMapped boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken (Γ := F) ())) :=
    (Formula.substituteMapped_of_renaming _ a).symm
  rw [e]
  apply mapped
  exact fun i => .inl ⟨Rigid.free (.there i),fun _ => .push⟩

theorem substitute_iff (a : OpenFormula lang F) (σ : VariableSubstitution lang F [] G) :
    Forms F.length 31 (LineCode.subst σ) 0 (formula a) y ↔ formula (a.substituteFree σ) = y := by
  apply mapped (β := boundId) (σ := σ)
  exact fun i => .inl ⟨rigid (σ i),fun _ => .get (entry σ i)⟩

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
