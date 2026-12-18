import Q5Bounds.Q5.Lower.ReserveNested

/-!
# Installing a delayed restriction method

Eleven points suffice in addition to the common prefix required by
either branch. The method has an entry edge at R+2. A later invocation
may use a different descriptor rank r, fixed when reserving the method.
-/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0
open ScopeSupportFibres (Position move)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveLive (high)
open MoveEntryTwiceTrace (Entry)
open MoveLiveNest (Strong)

variable {A : BinaryFamily} {m V d R r n : Nat} {s : Base m V}
  {z : Nat → Nat} {f : Nat}

private theorem before {a i} (h : act A m a i < m) : i < m := by
  by_contra! bad
  exact h.not_ge ((le_act A m a m le_rfl).trans (act_mono A m a bad))

/-- Produce the saved world's frame, retaining its own budget above
its coordinates. -/
private theorem savedFrame (q : Grid A m (last V d) z)
    {budget : Nat} (lt : z (last V d) < budget) (cap : budget < m) :
    ∃ u : Base m V, (∀ i, (u.coords i).val = z i.val) ∧
      u.head.val = z V ∧ u.budget.val = budget :=
  ⟨⟨q.frame.head,⟨budget,Nat.lt_succ_of_lt cap⟩,q.frame.coords,q.frame.rows,
    q.frame.ordered,q.frame.bounded.trans (show q.frame.budget ≤ (⟨budget,_⟩ : Position m)
      from lt.le),cap⟩,fun _ => rfl,rfl,rfl⟩

/-- All points of a pushed prefix are strictly below the second
image of its pivot, including the point used as the child budget. -/
private theorem prefixBelow (grid : Grid A m (n+11) z) {a j k : Nat}
    (step : act A m a (z (n+j)) = z (n+k)) (hj : 0 < j) (hj' : j ≤ 11) (hk : k ≤ 11)
    {u : Nat} (hu : u ≤ n) : act A m a (z u) < z (n+k) := by
  have lt := act_strict_below_cap A m a (z u) (z (n+j))
    (grid.strict (by omega) (by omega)) (by rw [step]; exact grid.live (by omega))
  rwa [step] at lt

private theorem innerBranch (grid : Grid A m (n+11) z)
    (p : Position m) (zero : p.val = z 0) (nEq : n = last V d)
    (first : act A m f (z 0) = z (n+1))
    (second : act A m f (z (n+1)) = z (n+2))
    (third : act A m f (z (n+2)) = z (n+3))
    (u : Base m V) (rows : ∀ i, (u.coords i).val = act A m f (z i.val))
    (head : u.head.val = act A m f (z V)) (budget : u.budget.val = z (n+8))
    (wide : r+2 ≤ V) : NestPlan A d r p u := by
  have hn : V ≤ n := by unfold last at nEq; omega
  let k : Fin (V+1) := ⟨r+2,by omega⟩
  have hk : k.val = r+2 := rfl
  obtain ⟨a,sa,ap,ac,an⟩ := grid.four (show 0 < n+2 by omega)
    (show n+2 < n+4 by omega) (Nat.lt_succ_self _) (by omega)
  obtain ⟨h,sh,hkB,hb,_⟩ := grid.four (show k.val < n+1 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)
  obtain ⟨g,sg,gc,gl,_⟩ := grid.four (show n+4 < n+6 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)
  let c := (A m).mul f h
  let q := fun i => act A m f (z i)
  let y := fun i => act A m g (act A m a (act A m c (q i)))
  have cap : y n < z (n+8) := by
    have h1 := prefixBelow (j := 1) (k := 2) grid hb (by decide) (by decide) (by decide) (u := n) le_rfl
    have h2 := act_strict_below_cap A m f _ _ h1 (by rw [third]; exact grid.live (by omega))
    rw [third] at h2
    have h3 := act_strict_below_cap A m a _ _
      (h2.trans (grid.strict (Nat.lt_succ_self _) (by omega)))
      (by rw [an]; exact grid.live (by omega))
    rw [an] at h3
    have h4 := act_strict_below_cap A m g _ _
      (h3.trans (grid.strict (Nat.lt_succ_self _) (by omega)))
      (by rw [gl]; exact grid.live (by omega))
    dsimp [y,c,q]
    rw [act_application]
    rw [gl] at h4
    exact h4.trans (grid.strict (Nat.lt_succ_self _) (by omega))
  have safe : y n < m := cap.trans (grid.live (by omega))
  have img : Grid A m n y := by
    have pre := grid.restrict (k := n) (by omega)
    exact (((pre.map f (before (before (before safe)))).map c
      (before (before safe))).map a (before safe)).map g safe
  have target : Grid A m (last V d) y := nEq ▸ img
  have yk : y k.val = z (n+6) := by
    dsimp [y,c,q]
    rw [act_application,hkB,second,ac,gc]
  have small {i} (hi : i ≤ n) : act A m a (q i) < z (n+4) := by
    have lt := act_strict_below_cap A m a _ _
      (prefixBelow (j := 1) (k := 2) grid second (by decide) (by decide) (by decide) hi)
      (by rw [ac]; exact grid.live (by omega))
    rwa [ac] at lt
  have low {i} (hi : i ≤ r+1) : y i = act A m a (q i) := by
    dsimp [y,c,q]
    rw [act_application,fixes_below_signature A m h _ (by rw [sh]; exact grid.strict (by omega) (by omega))]
    exact fixes_below_signature A m g _ ((small (i := i) (by omega)).trans_eq sg.symm)
  refine ⟨target.frame,a,g,c,target.reserve,?_,?_,⟨sa.trans zero.symm,?_,?_⟩,?_,?_,?_,?_⟩
  · change y (last V d) < u.budget.val
    rwa [budget,← nEq]
  · intro i _
    exact Fin.ext (congrArg (fun x => act A m g (act A m a (act A m c x))) (rows i).symm)
  · intro i hi
    exact Fin.ext ((low hi).trans (congrArg (act A m a) (rows i).symm))
  · refine ⟨k, hk.ge, ?_⟩
    change act A m a (y 0) < y k.val
    rw [yk,low (Nat.zero_le _)]
    have lt := act_strict_below_cap A m a _ _ (small (Nat.zero_le n))
      (by rw [an]; exact grid.live (by omega))
    rw [an] at lt
    exact lt.trans (grid.strict (Nat.lt_succ_self _) (by omega))
  · change p.val < (u.coords 0).val
    rw [rows,zero]
    exact (grid.strict (show 0 < n+1 by omega) (by omega)).trans_eq first.symm
  · change u.head.val < act A m a p.val
    rw [head,zero,ap]
    exact prefixBelow (j := 1) (k := 2) grid second (by decide) (by decide) (by decide) hn
  · dsimp [c]
    rw [signature_mul,sh,rows]
    exact act_mono A m f (grid.mono (by change min 1 V ≤ _; omega) (by omega))
  · change y (high V).val ≤ signature m g
    rw [low (by change min 1 V ≤ _; omega),sg]
    exact (small (by change min 1 V ≤ _; omega)).le

/-- Shared allocation for a strong outer declaration and an independent
saved restriction method. Both branches get the requested length d.
The last column on each branch is interior in the original table. -/
theorem Reserve.install (funds : Reserve A (d+11) s)
    (wide : R+2 ≤ V) (child : r+2 ≤ V) :
    ∃ (w u : Base m V) (f : Nat) (fs : List Nat),
      Reserve A d w ∧ w.budget < s.budget ∧ Rows A fs s w V ∧
      Strong A s.coords R w f ∧ (∀ i, s.coords i < w.coords 0) ∧
      Entry w u ⟨R+2,by omega⟩ ∧
      (∀ i, u.coords i = move A m f (s.coords i)) ∧
      NestPlan A d r (s.coords 0) u ∧
      (∀ a ∈ fs, (s.coords 0).val ≤ signature m a) ∧
      ∀ (X : MoveEntryPort.Space A m) (x : X.carrier),
        X.live x (s.coords (high V)) → X.act fs x = X.act [f] x := by
  obtain ⟨z,l⟩ := funds
  let n := last V d
  have hn : V ≤ n := by unfold n last; omega
  have grid : Grid A m (n+11) z := l.grid
  let j : Fin (V+1) := ⟨R+2,by omega⟩
  have hj : j.val = R+2 := rfl
  obtain ⟨f,sf,first,second,third⟩ := grid.four (show 0 < n+1 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)
  obtain ⟨h,sh,hjB,hb,_⟩ := grid.four (show j.val < n+1 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)
  obtain ⟨g,sg,gc,gx,_⟩ := grid.four (show n+2 < n+9 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) le_rfl
  let c := (A m).mul f h
  let q := fun i => act A m f (z i)
  let y := fun i => act A m g (act A m c (q i))
  have qLt {i} (hi : i ≤ n) : q i < z (n+2) :=
    prefixBelow (j := 1) (k := 2) grid second (by decide) (by decide) (by decide) hi
  have qGrid : Grid A m n q := (grid.restrict (by omega)).map f
    ((qLt le_rfl).trans (grid.live (by omega)))
  obtain ⟨u,rows,head,budget⟩ := savedFrame (V := V) (d := d) qGrid
    ((qLt le_rfl).trans (grid.strict (show n+2 < n+8 by omega) (by omega))) (grid.live (by omega))
  have cap : y n < z (n+11) := by
    have h1 := prefixBelow (j := 1) (k := 2) grid hb (by decide) (by decide) (by decide) (u := n) le_rfl
    have h2 := act_strict_below_cap A m f _ _ h1 (by rw [third]; exact grid.live (by omega))
    rw [third] at h2
    have h3 := act_strict_below_cap A m g _ _
      (h2.trans (grid.strict (show n+3 < n+9 by omega) (by omega)))
      (by rw [gx]; exact grid.live (by omega))
    dsimp [y,c,q]
    rw [act_application]
    rw [gx] at h3
    exact h3.trans (grid.strict (by omega) le_rfl)
  have safe := cap.trans grid.cap
  have img : Grid A m (last V d) y :=
    (qGrid.map c (before safe)).map g safe
  have yj : y j.val = z (n+9) := by
    dsimp [y,c,q]
    rw [act_application,hjB,second,gc]
  have low {i} (hi : i ≤ R+1) : y i = q i := by
    dsimp [y,c,q]
    rw [act_application,fixes_below_signature A m h _ (by rw [sh]; exact grid.strict (by omega) (by omega))]
    exact fixes_below_signature A m g _ ((qLt (i := i) (by omega)).trans_eq sg.symm)
  have dec (i : Fin (V+1)) (hi : i.val ≤ R+1) :
      img.frame.coords i = move A m f (s.coords i) :=
    Fin.ext ((low hi).trans (congrArg (act A m f) (l.rows i).symm))
  refine ⟨img.frame,u,f,[g,c,f],img.reserve,?_,?_,⟨sf.trans (l.rows 0).symm,dec,?_⟩,
    ?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · change y n < s.budget.val
    rw [l.budget]
    exact cap
  · intro i _
    exact Fin.ext (congrArg (fun x => act A m g (act A m c (act A m f x))) (l.rows i).symm)
  · refine ⟨j,⟨z (n+3),Nat.lt_succ_of_lt (grid.live (by omega))⟩,hj,?_,?_⟩
    · change z (n+3) < y j.val
      rw [yj]
      exact grid.strict (by omega) (by omega)
    · intro i hi
      change act A m f (y i.val) < z (n+3)
      rw [low hi,← third]
      exact act_strict_below_cap A m f _ _ (qLt (by omega)) (by rw [third]; exact grid.live (by omega))
  · intro i
    change (s.coords i).val < y 0
    rw [l.rows,low (Nat.zero_le _)]
    exact (grid.strict (show i.val < n+1 by omega) (by omega)).trans_eq first.symm
  · change u.budget.val < y j.val
    rw [budget,yj]
    exact grid.strict (by omega) (by omega)
  · intro i hi
    exact Fin.ext ((low (i := i.val) (by change i.val < R+2 at hi; omega)).trans (rows i).symm)
  · intro i
    exact Fin.ext ((rows i).trans (congrArg (act A m f) (l.rows i).symm))
  · exact innerBranch grid (s.coords 0) (l.rows 0) rfl first second third u rows head budget child
  · intro actor ha
    rw [l.rows]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [sg]; exact grid.mono (Nat.zero_le _) (by omega)
    · unfold c
      rw [signature_mul, sh]
      exact Nat.le_trans (grid.mono (Nat.zero_le _) (by omega))
        (le_act A m _ _ (grid.live (by omega)).le)
    · rw [sf]; exact Nat.le_refl _
  · intro X x live
    have hu : (high V).val ≤ R+1 := by change min 1 V ≤ _; omega
    have room : X.live (X.act [f] x) (u.coords (high V)) := by
      have bound : u.coords (high V) = move A m f (s.coords (high V)) :=
        Fin.ext ((rows _).trans (congrArg (act A m f) (l.rows _).symm))
      rw [bound]
      refine X.keep live [f] ?_
      change (move A m f (s.coords (high V))).val < m
      rw [← bound]
      exact Nat.lt_of_le_of_lt ((u.rows _).trans u.bounded) u.inside
    have ch : (u.coords (high V)).val ≤ signature m c := by
      dsimp [c]
      rw [rows,signature_mul,sh]
      exact qGrid.mono (by omega) (by omega)
    have gh : (u.coords (high V)).val ≤ signature m g := by
      rw [rows,sg]
      exact (qLt (by omega)).le
    rw [show [g,c,f] = [g] ++ ([c] ++ [f]) from rfl,X.append,X.append,
      X.fix room c ch,X.fix room g gh]

end Q5Bounds.Q5.Lower
