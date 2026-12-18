import Q5Bounds.Q5.Lower.Reserve
import Q5Bounds.Compiler.Commands

/-!
# The compiler cut rule with a finite grid

As in Compiler/Commands.lean the result is the original evaluator's
`Checked` judgement. The stored body is re-certified at every admissible
image of its saved world. Its grid travels along that same route.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable LaverWA0
open MoveEntryOwner (Obj)
open MoveEntryPort (Rows)
open MovePullFunding (Base)
open MoveLive

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
  {C : Context X V} {Q : Obj m → Obj m → Prop}
  {Γ : List (Family X)} {S T : Family X} {L R : Nat} {p d : Op}

def Command (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (L : Nat) (p : Op) : Prop :=
  ∀ (x : X.carrier) (s : Base m V) (E : Evidence m V) (vs : List Cell),
    Keeps A E → X.live x s → Reserve A L s → C.holds x s →
    Frame E s (types x Γ) vs → Checked A Q E s p vs

abbrev Build (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (S : Family X) (L : Nat) (p : Op) :=
  Command Q C (S.kont :: Γ) L p

def Body (Q : Obj m → Obj m → Prop) (C : Context X V)
    (Γ : List (Family X)) (S : Family X) (L : Nat) (p : Op) : Prop :=
  ∀ (x : X.carrier) (s : Base m V) (E : Evidence m V) (vs : List Cell),
    Keeps A E → X.live x s → Reserve A L s → C.holds x s →
    Frame E s (types x Γ) vs →
    ∀ args, Supply E s (S.run x) args → Checked A Q E s p (args ++ vs)

/-- The row comes from the declared type of the function. At every
later call the saved credit has the route required by the context.
The actual operand cells fill just the new formal arguments. -/
theorem saveBody (wide : S.rank ≤ V) (mode : ∀ x, Callable (S.run x))
    (body : Body Q C Γ S R d) (tail : Command Q C (S :: Γ) L p) :
    Command Q C Γ (cutCost L R) (.alloc d (List.range Γ.length) p) := by
  intro x s E vs keep live money book frame
  let i : Fin (V+1) := ⟨S.rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push,run,held⟩ := money.save i
  obtain ⟨caps,hits,refs,later⟩ := frame.capture A
  have fetchCaps : fetch vs (List.range Γ.length) = some (cells caps) := by
    have size : Γ.length = vs.length := by simpa [types] using frame.length
    rw [hits,size,fetch_all]
  have rows : Rows A [a] s t V := fun j _ => push.leftRows j
  have fix : X.act [a] x = x := by
    apply X.fix live
    rw [push.critical]
    have positive : 0 < S.rank := (S.height x) ▸ callable_pos (mode x)
    apply s.ordered.monotone
    change min 1 V ≤ S.rank
    exact (Nat.min_le_left 1 V).trans positive
  refine Checked.alloc (S := S.run x) (caps := caps) MoveEntryReserve.idle push.leftDrop rows (mode x)
    (show i.val = _ from (S.height x).symm) ⟨push.edge,push.low⟩
    push.saved fetchCaps ?_ ?_ ?_
  · intro z hz
    have cap := keep.move (t := u) (fs := []) (refs z hz) (fun j _ => push.rightRows j)
    rwa [Ty.map_nil] at cap
  · intro gs w image _ G stable captures args input
    have r : Rows A gs s w V := by
      intro j _
      rw [image.row,push.rightRows]
    have restored := later G w gs captures
    rw [types_act] at restored
    rw [S.act] at input
    rw [hits]
    exact body _ w G vs stable (X.keep live r)
      (held.keep image) (C.keep live book r) restored args input
  · intro G stable old ref
    have next := frame.keep keep rows
    have valid := C.keep live book rows
    have here := X.keep live rows
    rw [types_act,fix] at next
    rw [fix] at valid here
    exact tail x t G _ stable here run valid (.cons ref (next.mono old))

/-- Right code is certified before the left has delivered any result. -/
theorem bind (wide : S.rank+1 ≤ V) (left : Build Q C Γ S L p)
    (right : Command Q C (S :: Γ) R d) :
    Command Q C Γ (cutCost L R) (.alloc d (List.range Γ.length) p) := by
  refine saveBody (S := S.kont) wide (fun _ => trivial) ?_ left
  intro x s E vs keep live paid book frame args input
  change Supply E s (.kont (S.run x)) args at input
  cases input with
  | ret ref => exact right x s E _ keep live paid book (.cons ref frame)

end Q5Bounds.Q5.Lower
