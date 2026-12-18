import Q5Bounds.Compiler.Substitution

/-! Reduce the quantified class schema to one pair of methods in a
future frame. The caller chooses its subject after the class is saved.
No smallness proof relative to the class is among the inputs. -/
namespace LaverWA0.MoveLive.Source.ClassPoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Value Tuple Obj Within env rename)
open MoveEntryReserve (Paid idle save)
open MoveStructuralCutTransport (Program)
open MoveFundedCutRows (budget)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

local notation "tab" => Q5Bounds.tables
variable {F : Ctx} {m V : Nat} {s : Base m V} {L : Program} {code : Op}

abbrev bind (F : Ctx) := Item1Comprehension.bindings (σ := language) Kind.raw Kind.cls F

def atom (F : Ctx) : Formula language [.raw,.cls] F :=
  .rel .belongs (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil))

def point (D : Form (.raw::F)) : Formula language [.raw,.cls] F :=
  .iff (atom F) (D.substitute (bind F))

def instanceOf (D : Form (.raw::F)) : Form F :=
  .existsE .cls (.forallE .raw (point D))

def methods (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (x : Obj m) : Ty m :=
  let receipt := read (atom F) (cons x (cons C (empty m))) σ
  let field := read D (empty m) (cons x σ)
  .pair (.arr receipt field) (.arr field receipt)

theorem pointAt (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (x : Obj m) :
    Conv tab (read (point D) (cons x (cons C (empty m))) σ) (methods D σ C x) := by
  have field : Conv tab (read (D.substitute (bind F)) (cons x (cons C (empty m))) σ)
      (read D (empty m) (cons x σ)) :=
    read_subst tab D (bind F) (clear_all _) (Env.ext (fun i => nomatch i)
      (fun i => by cases i <;> rfl))
  exact .pair (.arr .same field) (.arr field .same)

private def offer (code : Op) := Op.alloc code [] (.wrap (.call 1 [0]))

end LaverWA0.MoveLive.Source.ClassPoint

namespace LaverWA0.MoveLive.Source.ClassPoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (signature fixes_below_signature)
open MoveEntryOwner (Tuple Obj Within env rename)
open MoveEntryReserve (idle save)
open MoveEntryDecoder (VectorAt moved)
open MoveFundedCutRows (budget)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {m V : Nat} {s t : Base m V} {q : VectorAt m V}
  {D : Desc F} {σ : Tuple m F} {a : Nat} {x : Obj m}

private theorem ownerUnder {fs : List Nat}
    (owner : Within (s.coords (high V)) (classKey q D σ)) (rows : Rows tab fs s t V) :
    Within (t.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := by
  have h : Live t (rename tab fs (classKey q D σ)) := fun {_} j =>
    Live.keep (s := s) (x := classKey q D σ) (@owner) rows j
  rw [classKey_map] at h
  exact @h

private theorem openBody (x : Obj m) (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) :
    Implements tab (fun _ _ => False) s
      (.arr (.bel x (classKey q D σ)) (payload D σ x)) idle (.unpack 0 1) [] := by
  intro fs w image _ G _ _ args inputs
  have handle := key.keep (fs := fs) (t := w) (fun j _ => image.row j)
  have here : Within (w.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := fun {_} j =>
    ownerUnder (fs := fs) (t := w) (σ := σ) (D := D) (@owner) (fun l _ => image.row l) j
  simp only [Ty.map,payload_map,classKey_map] at inputs
  cases inputs with
  | imp receipt caller => exact Checked.unpackClass rfl rfl handle (@here) receipt caller

private theorem fieldFixed (owner : Within (s.coords (high V)) (classKey q D σ))
    (live : Within (s.coords 0) x) (f : Nat) (hi : (s.coords (high V)).val ≤ signature m f) :
    (payload D σ x).map tab [f] = payload D σ x := by
  have scope := (classKey_live (D := D) (σ := σ) (q := q)).mp (@owner)
  have low : (s.coords 0).val ≤ signature m f :=
    Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
  have limit : (q (high V)).val ≤ signature m f :=
    Nat.le_trans (scope.1 (high V)).le hi
  rw [payload_map tab [f] D σ x, live.fix f low]
  exact congrArg (fun τ : Tuple m F => payload D τ x)
    (show Eq (α := Tuple m F) ((env tab m F).act [f] σ) σ by
      funext i j
      exact (scope.2 j).fix f limit)

private def methodsCode : Op :=
  .alloc issueCode [] (.alloc (.unpack 0 1) [] (.join (.call 1 [0])))

end LaverWA0.MoveLive.Source.ClassPoint
