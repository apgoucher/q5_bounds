import Q5Bounds.Compiler.Declarations

/-! The numeral operations and their membership tests. -/

namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value)
open ScopeSupportFibres (Name)

variable {F : Ctx}

theorem numTransparent (n : Expr F .num) : valueTerm n = true :=
  valueTerm_all n

theorem nuTransparent (n : Expr F .num) : valueTerm (nu n) = true := by
  exact valueTerm_all _

theorem nu_eval {w : Nat} (x : Tuple w F) (n : Expr F .num) :
    (nu n).eval (dataEnv (empty w) x) =
      Value.raw (.numeral (n.eval (numericalEnv (empty w) x))) := by
  rw [nu,FirstOrder.Term.eval,Arguments.eval,number_eval]
  rfl

private theorem nu_eq {w : Nat} (x : Tuple w F) (m n : Expr F .num) :
    (nu m).eval (dataEnv (empty w) x) = (nu n).eval (dataEnv (empty w) x) ↔
      m.eval (dataEnv (empty w) x) = n.eval (dataEnv (empty w) x) := by
  rw [nu_eval,nu_eval,number_eval,number_eval]
  exact ⟨fun h => congrArg Value.number (Name.numeral.inj (Value.raw.inj h)),
    fun h => congrArg (fun i => Value.raw (.numeral i)) (Value.number.inj h)⟩

open MovePullFunding (Base)

local notation "tab" => Q5Bounds.tables
variable {m V : Nat} {s : Base m V} {E : Evidence m V}

private abbrev top {F : Ctx} : Expr (.num :: F) .num := .fvar .here
private abbrev number (x : Tuple m F) (n : Expr F .num) : Nat :=
  n.eval (numericalEnv (empty m) x)

private theorem push (x : Tuple m F) (i : Nat) :
    numericalEnv (empty m) (cons (.number i) x) =
    (numericalEnv (empty m) x).pushFree (sort := Kind.num) (show NumericalEndpoint.standardModel.Carrier .num from i) :=
  Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)

private theorem oldNumber (x : Tuple m F) (i : Nat) (n : Expr F .num) :
    number (cons (.number i) x) (n.weakenFree Kind.num) = number x n := by
  unfold number
  rw [push,FirstOrder.Term.eval_weakenFree]

private theorem lessPositive (x : Tuple m F) (a b : Expr F .num) (h : number x a < number x b) :
    Positive (read (numLess a b) (empty m) x) := by
  have ar : Arithmetic (numLess a b) := ⟨rfl,rfl⟩
  rw [positive_read ar,ScopeNumerals.less_spec]
  change ∃ i : Nat, number x a + (i + 1) = number x b
  exact ⟨number x b - number x a - 1,by omega⟩

private abbrev parts (u : Raw F) (n : Expr F .num) : Form (.num::F) :=
  (.conj (.equal (u.weakenFree Kind.num) (nu top)) (numLess top (n.weakenFree Kind.num)))

private theorem membership (x : Tuple m F) (u : Raw F) (n : Expr F .num)
    (ok : valueTerm u = true) :
    (atForm m (member u (nu n))).run x = .mem (raw x u) (.raw (.numeral (number x n))) := by
  rw [read_member _ _ _ ok (nuTransparent n)]
  exact congrArg (Ty.mem (raw x u)) (nu_eval x n)

private def sum (a : Expr F .num) : Expr (.num::F) .num :=
  .app (σ := language) .add (.cons (a.weakenFree Kind.num)
    (.cons (.app (σ := language) .succ (.cons top .nil)) .nil))

private theorem useLess (x : Tuple m F) (a b : Expr F .num) {v : Cell} {xs : List Cell}
    {next : Op} (h : E s (read (numLess a b) (empty m) x) v)
    (body : ∀ (G : Evidence m V), (∀ w T c, E w T c → G w T c) → number x a < number x b →
      ∀ w, Checked tab (fun _ _ => False) G s next (w :: xs)) :
    Checked tab (fun _ _ => False) E s (.openWitness (.shuffle [] 0 next)) (v :: xs) := by
  let p := Formula.equal (sum a) (b.weakenFree Kind.num)
  refine Checked.openWitness (p := p.abstractFreeTop) (β := empty m) (σ := x) h ?_
  intro G stable old y w _ value
  cases y with
  | number i =>
    let z : Tuple m (.num::F) := cons (.number i) x
    have equation := stable.convert value (read_abstract tab p (empty m) x (.number i))
    refine Checked.equate (β := empty m) (σ := z) (j := 0) (sum a) (b.weakenFree Kind.num)
      (numTransparent _) (numTransparent _) rfl equation ?_
    intro eq
    rw [number_eval,number_eval] at eq
    have e : number z (a.weakenFree Kind.num) + (i+1) = number z (b.weakenFree Kind.num) :=
      Value.number.inj eq
    unfold z at e
    rw [oldNumber,oldNumber] at e
    exact body G old (by omega) w

open MoveEntryOwner (Tuple Within)
open ScopeSupportFibres (Position)

private theorem numeralWithin {m : Nat} (x : Tuple m F) (n : Expr F .num) (p : Position m) :
    Within p (raw x (nu n)) := by
  unfold raw nu
  rw [FirstOrder.Term.eval,Arguments.eval,number_eval]
  intro _ h; cases h

end LaverWA0.MoveLive.Source
