import Q5Bounds.Q5.Lower.MatrixEvalBuild

/-! Every bounded matrix has a finite table at every standard input.
Both truth and falsity rows are constructed by structural induction. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open MatrixCode (term form)
open Coding

namespace Build
variable {B : SortContext sig} {a : Nat} {η : Assignment B}

def Stack (η : Assignment B) (a : Nat) :=
  ∀ i : Variable B N, Can (tm (bvar i.index) a (η.boundVal i))

theorem Stack.bind (env : Stack η a) (x : Nat) :
    Stack (MatrixEval.bind η x) (pair x a) := by
  intro i
  cases i with
  | here => exact leaf (.here (x := x) (a := a))
  | there j => exact unary (env j) (fun _ h => .there (x := x) (i := j.index) h)

theorem build_term (env : Stack η a) : (t : Arg B) → Can (tm (term t) a (readArg t η))
  | .bvar i => env i
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => leaf .zero
  | .app Item1SchemaChallenge.Func.succ (.cons x .nil) =>
    unary (build_term env x) (fun _ r => Step.succ (x := term x) r)
  | .app Item1SchemaChallenge.Func.add (.cons x (.cons y .nil)) =>
    both (build_term env x) (build_term env y)
      (fun _ r s => Step.add (x := term x) (y := term y) r s)
  | .app Item1SchemaChallenge.Func.mul (.cons x (.cons y .nil)) =>
    both (build_term env x) (build_term env y)
      (fun _ r s => Step.mul (x := term x) (y := term y) r s)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

open Classical in
noncomputable def bit (p : Prop) := if p then 1 else 0
theorem bit_one {p} (h : p) : bit p = 1 := if_pos h
theorem bit_zero {p} (h : ¬p) : bit p = 0 := if_neg h
theorem bit_spec (p : Prop) : bit p = 1 ↔ p := by
  by_cases h : p
  · exact ⟨fun _ => h,bit_one⟩
  · exact ⟨fun e => (Nat.zero_ne_one ((bit_zero h).symm.trans e)).elim,bit_one⟩

theorem branches {w t p a r : Nat} (cond : Nat → Prop)
    (bound : Can (tm t (pair 0 (pair 0 a)) w))
    (each : ∀ i, Can (fm p (pair i a) (bit (cond i))))
    (st : ∀ s, tm t (pair 0 (pair 0 a)) w ∈ s →
      (∀ i < w, cond i → fm p (pair i a) 1 ∈ s) →
      (∀ i < w, ¬cond i → fm p (pair i a) 0 ∈ s) → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := bound
  obtain ⟨v,k,j⟩ := many (w := w) (fun i => fm p (pair i a) (bit (cond i))) (fun i _ => each i)
  apply insert (g.append k)
  apply st _ (List.mem_append_left _ h)
  · intro i l yes
    exact List.mem_append_right _ (by simpa only [bit_one yes] using j i l)
  · intro i l no
    exact List.mem_append_right _ (by simpa only [bit_zero no] using j i l)

set_option maxHeartbeats 650000 in
theorem build_formula (env : Stack η a) {p : Formula sig B []} (hp : RawEndpoint.Bounded p) :
    Can (fm (form p) a (bit (p.satisfies η))) := by
  induction hp generalizing a with
  | top => rw [bit_one (show Formula.satisfies η .truth from trivial)]; exact leaf .top
  | bot => rw [bit_zero (show ¬Formula.satisfies η .falsum from id)]; exact leaf .bot
  | eq x y =>
    exact both (build_term env x) (build_term env y) (fun _ r s =>
      Step.eq (x := term x) (y := term y) r s (bit_spec _))
  | less x y =>
    rw [form_lt]
    have l := build_term (env.bind 0) (shift x)
    have r := build_term (env.bind 0) (shift y)
    rw [shift_value] at l r
    exact both l r (fun _ h k => Step.lt h k ((bit_spec _).trans (less_iff x y η)))
  | @neg B p _ ih =>
    exact unary (ih env) (fun _ h => Step.neg (x := form p) h
      ((bit_spec _).trans (not_congr (bit_spec _)).symm))
  | @and B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.and (x := form p) (y := form q) h k
      ((bit_spec _).trans (and_congr (bit_spec _) (bit_spec _)).symm))
  | @or B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.or (x := form p) (y := form q) h k
      ((bit_spec _).trans (or_congr (bit_spec _) (bit_spec _)).symm))
  | @imp B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.imp (x := form p) (y := form q) h k
      ((bit_spec _).trans (imp_congr (bit_spec _) (bit_spec _)).symm))
  | @iff B p q _ _ ih jh =>
    exact both (ih env) (jh env) (fun _ h k => Step.iff (x := form p) (y := form q) h k
      ((bit_spec _).trans (iff_congr (bit_spec _) (bit_spec _)).symm))
  | @exLt B p t _ ih =>
    rw [form_ex]
    have l := build_term ((env.bind 0).bind 0) (shift (shift t))
    rw [shift_value,shift_value] at l
    apply branches (fun i => p.satisfies (bind η i)) l (p := form p) (fun i => ih (env.bind i))
    intro s h yes no
    refine Step.ex h ?_ ?_
    · intro e
      obtain ⟨i,lt,good⟩ := (bit_spec _).mp e
      have small := (limit_iff t η i).mp lt
      exact ⟨i,small,yes i small good⟩
    · intro e i lt
      exact no i lt (fun good => e (bit_one ⟨i,(limit_iff t η i).mpr lt,good⟩))
  | @allLt B p t _ ih =>
    rw [form_all]
    have l := build_term ((env.bind 0).bind 0) (shift (shift t))
    rw [shift_value,shift_value] at l
    apply branches (fun i => p.satisfies (bind η i)) l (p := form p) (fun i => ih (env.bind i))
    intro s h yes no
    refine Step.all h ?_ ?_
    · intro e i lt
      exact yes i lt ((bit_spec _).mp e i ((limit_iff t η i).mpr lt))
    · intro e
      by_contra bad
      apply e
      apply bit_one
      intro i lt
      have small := (limit_iff t η i).mp lt
      exact Classical.byContradiction fun f => bad ⟨i,small,no i small f⟩

end Build

theorem table_of_true {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (code : ρ 1 = MatrixCode.encode p) (h : witnessed p (ρ 0)) : Table.accept.eval ρ := by
  let n := ρ 0
  have empty : Build.Stack (Env.empty (M := fullModel)) 0 := fun i => nomatch i
  have c := Build.build_formula (empty.bind n) hp
  change Build.Can (Build.fm (MatrixCode.encode p) (pair n 0) (Build.bit (witnessed p n))) at c
  rw [Build.bit_one h] at c
  obtain ⟨s,g,hit⟩ := c
  apply Table.from_list ρ g.valid
  rw [code]
  exact hit

end Q5Bounds.Q5.Lower.MatrixEval
