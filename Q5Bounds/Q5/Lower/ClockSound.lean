import Q5Bounds.Q5.Lower.ClockCall

/-! Soundness uses the current numerical budget for recursive entries
and the finite local program for the native administrative steps. -/
namespace Q5Bounds.Q5.Lower.Clock

open LaverWA0 LaverWA0.MoveLive
open Q5Bounds.FiniteTable (BinaryFamily)
open MovePullFunding (Base)
open MoveEntryOwner (Obj)

variable {m V d : Nat} {A : BinaryFamily} {s : Base m V} {S : Ty m}
    {v : Cell} {xs : List Cell} {op : Op}

private theorem transfer (fn : Timed A d s S v) (args : Supply (Timed A d) s S xs) :
    ∃ t : Base m V, t.budget < s.budget ∧ Plan A (Timed A d) t := by
  by_cases e : v = .arith
  · subst v
    obtain ⟨w,_,T,value,bad⟩ := argument (arithmeticCell fn) args
    obtain ⟨_,_,_,t,drop,child⟩ := probe value bad
    exact ⟨t,drop,child⟩
  obtain ⟨_,_,_,t,_,drop,child⟩ := dispatch e fn args
  exact ⟨t,drop,child⟩

private def Prior (A : BinaryFamily) (m V D : Nat) : Prop :=
  ∀ {t : Base m V}, t.budget.val < D → ∀ {d}, t.budget.val ≤ d → Plan A (Timed A d) t → False

private theorem native {s : Base m V} {op : Op} {xs : List Cell} {D : Nat} (prior : Prior A m V D)
    (top : s.budget.val ≤ D) (valid : s.budget.val ≤ d)
    (cmd : Checked A Only (Timed A d) s op xs) : False := by
  cases cmd with
  | finish hv hm value mark post =>
    exact post
  | shuffle lookup child =>
    exact native prior top valid child
  | join l r next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.pair l r))
  | fields pair next =>
    cases pair with
    | fn mode => exact False.elim mode
    | pair l r =>
      exact native prior top valid
        (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ _ l r)
    | arith yes =>
      obtain ⟨l,r⟩ := positive_pair yes
      exact native prior top valid
        (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ _ (.arith l) (.arith r))
  | inl value next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.left value))
  | inr value next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.right value))
  | cases choice l r =>
    cases choice with
    | fn mode => exact False.elim mode
    | left value =>
      exact native prior top valid
        (l (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ value)
    | right value =>
      exact native prior top valid
        (r (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ value)
    | arith yes =>
      rcases positive_either yes with left | right
      · exact native prior top valid
          (l (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ (.arith left))
      · exact native prior top valid
          (r (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) _ (.arith right))
  | wrap y live value next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.witness y live value))
  | @openWitness _ _ B F i p β σ _ _ _ pkg next =>
    generalize eq : Ty.someValue i p β σ = W at pkg
    cases pkg with
    | fn mode => subst W; exact False.elim mode
    | @witness _ _ _ _ _ b ξ _ y live value =>
      simp only [Ty.someValue.injEq] at eq
      obtain ⟨rfl,rfl,rfl,ep,eb,ed⟩ := eq
      cases eq_of_heq ep
      have same : Eq (α := Ty m) (read p (cons y b) ξ) (read p (cons y β) σ) :=
        congrArg₂ (fun z w => read p (cons y z) w) (eq_of_heq eb).symm (eq_of_heq ed).symm
      rw [same] at value
      exact native prior top valid
        (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) y _ live value)
    | arith yes =>
      subst W
      obtain ⟨y,live,value⟩ := positive_someValue yes
      exact native prior top valid
        (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) y _ (Live.any live _) (.arith value))
    | tick | pair | left | right | bound | fact | nestedTicket | ticket | classTicket | literal | refl => contradiction
  | grant h next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.arith h))
  | mark h live next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.fact h live))
  | certify fact next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.ofAtom fact))
  | consult _ proof next =>
    exact native prior top valid (next (Timed.dormant proof))
  | @refl _ _ _ _ _ β σ _ _ t next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.refl (identityOf A β σ t).atom))
  | @dataEq _ _ _ _ _ β σ _ _ t u ht hu eq next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.refl (identityFrom A β σ t u ht hu eq).atom))
  | reveal _ value next =>
    exact native prior top valid (next value.isSmall)
  | literal h next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ x => x) (.literal h))
  | memberOfNumeral _ proof next =>
    cases proof with
    | fn mode => exact False.elim mode
    | arith h => exact (positive_mem h).elim
    | literal lt =>
      exact native prior top valid (next _ rfl lt)
  | @equate _ _ _ _ _ β σ _ _ _ _ t u ht hu _ proof next =>
    have e := identityOut (A := A) (β := β) (σ := σ) t u ht hu
      ((Timed.dormant (p := .equal t u) (β := β) (σ := σ) proof).imp_left Atom.identity)
    exact native prior top valid (next e)
  | challenge hv value bad =>
    obtain ⟨_,_,path,t,drop,child⟩ := probe value bad
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
  | call _ _ fn args =>
    obtain ⟨_,drop,child⟩ := transfer fn args
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
  | rawSmall found value next =>
    exact native prior top valid
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (.bound value))
  | declare drop _ _ next | advance drop next =>
    exact native prior ((Fin.lt_def.mp drop).le.trans top) ((Fin.lt_def.mp drop).le.trans valid) next
  | packClass found field key owner live push next =>
    exact native prior ((Fin.lt_def.mp push.leftDrop).le.trans top) ((Fin.lt_def.mp push.leftDrop).le.trans valid)
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (depositClass key (@owner) live field push))
  | @unpackClass _ _ _ _ _ _ _ _ _ _ _ _ k hv hk key owner token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,_,u,_,past,_,field⟩ := inspectClass token
      obtain ⟨_,_,path,t,lower,child⟩ := probe field (positive_kont.mp (arithmeticCell caller))
      have drop := lower.trans (past.trans_le ((s.rows _).trans s.bounded))
      exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchClass key (@owner) token caller e
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
  | packNested found field key owner _ mark push next =>
    exact native prior ((Fin.lt_def.mp push.leftDrop).le.trans top) ((Fin.lt_def.mp push.leftDrop).le.trans valid)
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (depositNested key owner mark field push))
  | @unpackNested _ _ _ _ _ σ _ _ _ _ _ _ _ k hv hk key _ token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,guard,u,_,past,saved,field⟩ := inspectNested token
      have bad := nestedNegative (σ := σ) key saved guard (positive_kont.mp (arithmeticCell caller))
      obtain ⟨_,_,path,t,lower,child⟩ := probe field bad
      have drop := lower.trans (past.trans_le ((s.rows 0).trans s.bounded))
      exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchNested key token caller e
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
  | pack found field key owner guard push next =>
    exact native prior ((Fin.lt_def.mp push.leftDrop).le.trans top) ((Fin.lt_def.mp push.leftDrop).le.trans valid)
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h) (deposit key owner (recover guard) field push))
  | @unpack _ _ _ _ _ _ _ _ _ _ _ _ k hv hk key owner token caller =>
    by_cases e : k = .arith
    · subst k
      obtain ⟨_,_,rfl,_,u,_,past,_,field⟩ := inspect token
      obtain ⟨_,_,path,t,lower,child⟩ := probe field (positive_kont.mp (arithmeticCell caller))
      have drop := lower.trans (past.trans_le ((s.rows 0).trans s.bounded))
      exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
    obtain ⟨n,field,b,body,caps,t,rfl,rfl,drop,child⟩ := dispatchOpen key owner token caller e
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans valid) child
  | alloc L drop _ mode rank slot paid _ kept body next =>
    exact native prior ((Fin.lt_def.mp drop).le.trans top) ((Fin.lt_def.mp drop).le.trans valid)
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ h => h)
        (.fn mode rank slot kept (fun gs w img G keep caps args supplied =>
          .native (body gs w img (paid.keep img (fun _ _ => trivial)) G keep caps args supplied))))
termination_by sizeOf op
decreasing_by all_goals subst op; simp <;> omega

private theorem oneBudget {D : Nat} (prior : Prior A m V D)
    {E : Evidence m V} (p : Plan A E s) (top : s.budget.val ≤ D) :
    ∀ d, s.budget.val ≤ d → E = Timed A d → False := by
  induction p with
  | native cmd =>
    rintro d h rfl
    exact native prior top h cmd
  | call fn args =>
    rintro d h rfl
    obtain ⟨_,drop,child⟩ := transfer fn args
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans h) child
  | reject x bad =>
    rintro d h rfl
    obtain ⟨_,_,_,_,drop,child⟩ := probe x bad
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans h) child
  | @ask E s _ cont =>
    rintro d h rfl
    exact cont (Timed A s.budget.val) (timedKeeps A _) (fun _ _ _ a => a.weaken h)
      (test A s) top _ le_rfl rfl
  | @save E s t u S caps j drop mode rank slot kept body next _ _ =>
    rintro d h rfl
    have newCell : Timed A d t S (.fn s.budget.val (.call 0 []) (cells caps)) :=
      .fn mode rank slot kept body
    exact prior ((Fin.lt_def.mp drop).trans_le top) ((Fin.lt_def.mp drop).le.trans h)
      (next (Timed A d) (timedKeeps A d) (fun _ _ _ a => a) _ newCell)

/-- An active plan with impossible exit cannot be funded. In a native
command the clock is allowed to lag behind the available time. The tester
refreshes it at the precise state in which it consults a receipt. -/
theorem sound (h : s.budget.val ≤ d) (plan : Plan A (Timed A d) s) : False := by
  have all (D : Nat) : Prior A m V D := by
    induction D with
    | zero => intro t h; omega
    | succ D ih =>
      intro t ht d hd p
      exact oneBudget ih p (Nat.le_of_lt_succ ht) d hd rfl
  exact oneBudget (all s.budget.val) plan le_rfl d h rfl

end Q5Bounds.Q5.Lower.Clock
