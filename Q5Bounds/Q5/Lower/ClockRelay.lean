import Q5Bounds.Compiler.Store
import Q5Bounds.Q5.Lower.ClockStore

namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (rebase square through_mono)
open MovePullFunding (Base)
open MoveEntryOwner (Obj Tuple Value Within env)
open MoveEntryDecoder (VectorAt Handle Decoded)
open MoveEntryReserve (image Image Save idle)
open MoveStructuralCutTransport (Program)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)

variable {m V : Nat} {A : BinaryFamily} {d : Nat} {s t u : Base m V} {i : Fin (V+1)}
  {a b g : Nat} {r : Nat} {q : VectorAt m V} {L R : Program}
  {F : Ctx} {D : Desc F} {σ : Tuple m F} {x : Obj m} {v : Cell} {S : Ty m}

theorem capture (push : Save A s t u i g L R (fun _ => True))
    (old : Timed A d s S v) : Timed A d u S v := by
  have updated := old.keep (t := u) (fs := []) (fun j _ => push.rightRows j)
  rwa [Ty.map_nil] at updated

/-- The annotation on a marked value does not require any recursive
evidence. Captured parameters keep their own, stricter bound. -/

theorem deposit (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ)) (guard : Within (q 0) x)
    (field : Timed A d s (payload D σ x) v)
    (push : Save A s t u 0 g L idle (fun _ => True)) :
    Timed A d t (.mem x (.marked q D σ)) (.token s.budget.val v) :=
  .ticket push.edge ⟨key.crit,fun i hi => (push.rightRows i).trans (key.row i hi)⟩
    (after push owner).1 guard (capture push field)

/-- The active marker supplies the syntax and assignment. No shared
history of the receipt and opener is assumed. -/
theorem inspect (token : Timed A d s (.mem x (.marked q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within (q 0) x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords 0 ∧
        Decoded A q (formulaRank D) w b ∧ Timed A d w (payload D σ x) field := by
  generalize eq : Value.marked q D σ = c at token
  cases token with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | literal => contradiction
  | nestedTicket =>
    unfold MoveLiveNest.nested at eq
    simp only [Value.marked.injEq] at eq
    omega
  | @ticket s w G E τ p x stamp b field past rows fit guard proof =>
    simp only [Value.marked.injEq,heq_eq_eq] at eq
    obtain ⟨_,rfl,rfl,eD,eσ⟩ := eq
    cases eq_of_heq eD
    have sub : payload D σ x = payload D τ x :=
      congrArg (fun ρ : Tuple m _ => payload D ρ x) (eq_of_heq eσ)
    exact ⟨stamp,field,rfl,guard,w,b,past,rows,sub.symm ▸ proof⟩

/-- Only the evaluator inspects the proof behind an incoming mark. -/
theorem recover {xs : List Cell} (g : Guard (Timed A d) s xs x q D σ) :
    Within (q 0) x := by
  cases g with
  | scope h => exact h
  | argument _ mark =>
    exact (MoveLiveNest.small_iff MoveLiveNest.guardAt_outer).mp mark.isSmall

theorem unpack (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ))
    (token : Timed A d s (.mem x (.marked q D σ)) v)
    (slot : Entry s t i) (rank : i.val = formulaRank D + 1) :
    ∃ stamp field, v = .token stamp field ∧
      ∃ (f : Nat) (w : Base m V), Image A [f] t w ∧ w.budget < s.budget ∧
        signature m f = (s.coords 0).val ∧ Timed A d w (payload D σ x) field := by
  obtain ⟨n,field,eq,guard,u,b,edge,saved,ref⟩ := inspect token
  obtain ⟨f,w,image,drop,crit,rows⟩ := relay key saved edge slot rank
  refine ⟨n,field,eq,f,w,image,drop,crit,?_⟩
  have aligned := ref.keep (show Rows A [a] u w (payload D σ x).rank by
    rw [payload_rank]; exact rows)
  rw [payload_map,guard.fix a key.crit.ge] at aligned
  have keep : Eq (α := Tuple m F) ((env A m F).act [a] σ) σ :=
    (env A m F).fix owner.2 a key.crit.ge
  exact Eq.mp (congrArg (fun ρ : Tuple m F => Timed A d w (payload D ρ x) field) keep) aligned

/-- Redeem a formal receipt against a formal continuation. The actual
payload and the continuation's captures meet for the first time in w. -/
theorem dispatchOpen {k : Cell} (key : Handle A q (formulaRank D) s a)
    (owner : Within (s.coords 0) (.marked q D σ))
    (token : Timed A d s (.mem x (.marked q D σ)) v)
    (caller : Timed A d s (.kont (payload D σ x)) k) (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Plan A (Timed A d) w := by
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i mode rank slot kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank] using rank
    obtain ⟨n,field,hit,f,w,image,drop,crit,proof⟩ := unpack key owner token slot step
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (Timed A d) (timedKeeps A d)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    obtain ⟨_,_,_,guard,_⟩ := inspect token
    have live := raise guard (owner.1 0).le
    have fixed : Eq (α := Tuple m F) ((env A m F).act [f] σ) σ :=
      (env A m F).fix owner.2 f (le_trans (owner.1 0).le crit.ge)
    apply Supply.ret
    rw [payload_map,live.fix f crit.ge]
    exact Eq.mp (congrArg (fun ρ : Tuple m F => Timed A d w (payload D ρ x) field) fixed.symm) proof

end Q5Bounds.Q5.Lower.Clock

/-! The operand fixes the private vector and its parameters. Either
decoder fixes the subject because a raw argument lives below row zero.
The actual payload enters the transported continuation at its saved
grade in a world with a strictly smaller budget. -/
namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple Within env)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt)
open MoveReserve (rebase)

variable {m V : Nat} {A : BinaryFamily} {d : Nat} {s : Base m V}
    {q : VectorAt m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {x : Obj m} {v k : Cell} {a : Nat}

/-- Saving the field at the class row preserves the raw frontier.
No proof of smallness relative to the class is required. -/
theorem depositClass {t u : Base m V} {L : MoveStructuralCutTransport.Program} {f : Nat}
    (key : ClassHandle A q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ))
    (live : Within (s.coords 0) x) (field : Timed A d s (payload D σ x) v)
    (push : MoveEntryReserve.Save A s t u (high V) f L MoveEntryReserve.idle (fun _ => True)) :
    Timed A d t (.bel x (classKey q D σ)) (.token s.budget.val v) := by
  have below : (0 : Fin (V+1)) < high V :=
    lt_of_not_ge (fun h => key.gap.not_ge (by rw [le_antisymm h (Fin.zero_le _) ]))
  refine Timed.classTicket (b := a) push.edge
    ⟨key.crit,(push.rightRows 0).trans key.zero,key.gap,
      fun i hi => (push.rightRows i).trans (key.row i hi)⟩ ?_ ?_ (capture push field)
  · apply classKey_live.mpr
    have valid := (classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)
    refine ⟨fun i => ?_,valid.2⟩
    have old : s.coords (high V) < t.coords (high V) := by
      rw [← push.rightRows]
      exact lt_of_le_of_lt ((u.rows _).trans u.bounded) push.edge
    exact (valid.1 i).trans old
  · rw [push.low 0 below,push.rightRows]
    exact live

theorem inspectClass (token : Timed A d s (.bel x (classKey q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within (s.coords 0) x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords (high V) ∧
        ClassSaved A q (formulaRank D) w b ∧ Timed A d w (payload D σ x) field := by
  generalize eq : classKey q D σ = c at token
  cases token with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_bel h).elim
  | tick => unfold classKey Clock.key at eq; cases eq
  | @classTicket s w G R τ p x stamp b field past rows _ live proof =>
    obtain ⟨rfl,rfl,hD,hτ⟩ := classKey_inj eq
    cases eq_of_heq hD
    have same := congrArg (fun ρ : Tuple m _ => payload D ρ x) (eq_of_heq hτ)
    exact ⟨stamp,field,rfl,live,w,b,past,rows,same.symm ▸ proof⟩

theorem dispatchClass (key : ClassHandle A q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ))
    (token : Timed A d s (.bel x (classKey q D σ)) v)
    (caller : Timed A d s (.kont (payload D σ x)) k) (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Plan A (Timed A d) w := by
  obtain ⟨n,field,hit,live,t,b,past,saved,ref⟩ := inspectClass token
  have old : Within (q (high V)) x := raise live (key.zero.le.trans key.gap.le)
  have params : (env A m F).live σ (q (high V)) := ((classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)).2
  have fixed (g : Nat) (highEnough : (q (high V)).val ≤ Q5Bounds.FiniteTable.signature m g) :
      (payload D σ x).map A [g] = payload D σ x := by
    rw [payload_map,old.fix g highEnough]
    exact congrArg (fun ρ : Tuple m F => payload D ρ x)
      ((env A m F).fix params g highEnough)
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i mode rank slot kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank D σ x] using rank
    obtain ⟨w,image,drop,critical,rows⟩ := classRelay key saved past slot step
    let f := rebase A m [a] b
    have updated := ref.keep (t := w) (fs := [a]) (by rw [payload_rank D σ x]; exact rows)
    rw [fixed a key.crit.ge] at updated
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (Timed A d) (timedKeeps A d)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    apply Supply.ret
    have bound := ((classKey_live (D:=D) (σ:=σ) (q:=q)).mp (@owner)).1 (high V)
    rw [fixed f (le_trans bound.le critical.ge)]
    exact updated

end Q5Bounds.Q5.Lower.Clock

namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Value Tuple Within env rename)
open MovePullFunding (Base)
open MoveEntryReserve (Save idle)
open MoveEntryDecoder (VectorAt)
open MoveStructuralCutTransport (Program)
open MoveLiveNest (nested Handle Saved guardAt_nested)
open MoveReserve (rebase)

variable {m V : Nat} {A : BinaryFamily} {d : Nat} {s t u : Base m V}
    {p : Position m} {q : VectorAt m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {x : Obj m} {v k mark : Cell} {a b f : Nat} {L : Program}

theorem depositNested (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ))
    (small : Timed A d s (.small x (nested p q D σ)) mark)
    (field : Timed A d s (payload D ((env A m F).act [a] σ) x) v)
    (push : Save A s t u 0 f L idle (fun _ => True)) :
    Timed A d t (.mem x (nested p q D σ)) (.token s.budget.val v) :=
  .nestedTicket (b := a) push.edge
    ⟨key.crit,fun i hi => (push.rightRows i).trans (key.row i hi)⟩
    (after push owner) ((MoveLiveNest.small_iff guardAt_nested).mp small.isSmall) (capture push field)

/-- Recover the original field from the token for this exact nested owner. -/
theorem inspectNested (token : Timed A d s (.mem x (nested p q D σ)) v) :
    ∃ stamp field, v = .token stamp field ∧ Within p x ∧
      ∃ (w : Base m V) (b : Nat), w.budget < s.coords 0 ∧
        Saved A p q (formulaRank D) w b ∧
          Timed A d w (payload D ((env A m F).act [b] σ) x) field := by
  generalize eq : nested p q D σ = c at token
  cases token with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | literal => contradiction
  | ticket =>
    unfold nested at eq
    simp only [Value.marked.injEq] at eq
    omega
  | @nestedTicket s w G E τ q' p' x stamp b field past rows fit guard proof =>
    have h := eq
    unfold nested at h
    simp only [Value.marked.injEq,heq_eq_eq] at h
    obtain ⟨_,rfl,_,eD,_⟩ := h
    cases eq_of_heq eD
    obtain ⟨rfl,rfl,same⟩ := MoveLiveNest.recover eq
    have sub := congrArg (fun ρ : Tuple m F => payload D ((env A m F).act [b] ρ) x) same
    exact ⟨stamp,field,rfl,guard,w,b,past,rows,sub.symm ▸ proof⟩

theorem dispatchNested (key : Handle A p q (formulaRank D) s a)
    (token : Timed A d s (.mem x (nested p q D σ)) v)
    (caller : Timed A d s (.kont (payload D ((env A m F).act [a] σ) x)) k)
    (ordinary : k ≠ .arith) :
    ∃ n field b body caps, ∃ w : Base m V,
      v = .token n field ∧ k = .fn b body caps ∧ w.budget < s.budget ∧
      Plan A (Timed A d) w := by
  obtain ⟨n,field,hit,guard,t,b,past,saved,ref⟩ := inspectNested token
  cases caller with
  | arith => exact (ordinary rfl).elim
  | @fn s u S body caps stamp i mode rank slot kept checked =>
    have step : i.val = formulaRank D + 1 := by
      simpa only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x] using rank
    obtain ⟨w,image,drop,rows,member,agreement⟩ :=
      MoveLiveNest.relay key saved past slot step x guard σ
    let f := rebase A m [a] b
    have updated := ref.keep (t := w) (fs := [a]) (by rw [payload_rank D ((env A m F).act [b] σ) x]; exact rows)
    rw [payload_map A [a] D ((env A m F).act [b] σ) x] at updated
    refine ⟨n,field,stamp,body,cells caps,w,hit,rfl,drop,?_⟩
    refine checked [f] w image (Timed A d) (timedKeeps A d)
      (fun z hz => (kept z hz).keep (fun l _ => image.row l)) [field] ?_
    apply Supply.ret
    rw [payload_map A [f] D ((env A m F).act [a] σ) x,member]
    exact Eq.mp (congrArg (fun ρ : Tuple m F => Timed A d w (payload D ρ (rename A [a] x)) field)
      agreement.symm) updated

end Q5Bounds.Q5.Lower.Clock
