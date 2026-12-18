import Q5Bounds.Q5.Lower.ClockSound
import Q5Bounds.Q5.Lower.Reserve

/-!
# The progressive clock class

Specialise literal heredity at one fixed class. At a positive numeral
ask only for the immediately preceding numeral. The callback reads
its receipt after any intervening transfers. One further strict drop
then makes the successor receipt valid in the new frame.
-/

namespace Q5Bounds.Q5.Lower.Clock

open LaverWA0 LaverWA0.MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open MoveEntryOwner (Obj Tuple Value Within env rename)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (Image)

variable {m V i d L R : Nat} {A : BinaryFamily}
  {E : Evidence m V} {s t : Base m V} {S T : Ty m} {v : Cell}

abbrev Fixed (A : BinaryFamily) (S : Ty m) := ∀ fs, S.map A fs = S

private theorem carried (k : Keeps A E) (p : E s S v) (fix : Fixed A S)
    {fs} (h : Rows A fs s t V) : E t S v := by
  have move := k.move (s := s) (t := t) (fs := fs) p (fun j _ => h j (Nat.le_of_lt_succ j.isLt))
  rwa [fix] at move

private theorem install {caps : Caps m} (fund : Reserve A (cutCost L R) s)
    (wide : S.rank ≤ V) (mode : Callable S) (keep : Keeps A E)
    (capture : ∀ z ∈ caps, E s z.1 z.2)
    (body : ∀ fs (w : Base m V) (G : Evidence m V), Reserve A R w → Keeps A G →
      (∀ z ∈ caps, G w (z.1.map A fs) z.2) →
      ∀ args, Supply G w (S.map A fs) args → Plan A G w)
    (tail : ∀ (f : Nat) (w : Base m V) (G : Evidence m V), Reserve A L w → w.budget < s.budget →
      Rows A [f] s w V → (s.coords 0).val ≤ signature m f → Keeps A G → (∀ u U a, E u U a → G u U a) →
      ∀ v, G w S v → Plan A G w) :
    Plan A E s := by
  let j : Fin (V+1) := ⟨S.rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push,run,held⟩ := fund.save j
  refine Plan.save (S := S) (caps := caps) (u := u) (j := j) push.leftDrop mode rfl
    ⟨push.edge,push.low⟩ ?_ ?_ (tail a t · run push.leftDrop (fun j _ => push.leftRows j) (lower push))
  · intro z hz
    have h := keep.move (t := u) (fs := []) (capture z hz) (fun j _ => push.rightRows j)
    rwa [Ty.map_nil] at h
  · intro fs w im G stable
    exact body fs w G (held.keep im) stable

private theorem installOne (fund : Reserve A (cutCost L R) s)
    (wide : S.rank ≤ V) (mode : Callable S) (keep : Keeps A E) (capture : E s T v)
    (body : ∀ fs (w : Base m V) (G : Evidence m V), Reserve A R w → Keeps A G →
      G w (T.map A fs) v → ∀ args, Supply G w (S.map A fs) args → Plan A G w)
    (tail : ∀ (f : Nat) (w : Base m V) (G : Evidence m V), Reserve A L w → w.budget < s.budget →
      Rows A [f] s w V → (s.coords 0).val ≤ signature m f → Keeps A G → (∀ u U a, E u U a → G u U a) →
      ∀ v, G w S v → Plan A G w) :
    Plan A E s := by
  apply install (caps := [(T,v)]) fund wide mode keep _ _ tail
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact capture
  · intro fs w G r k saved
    exact body fs w G r k (saved _ (List.mem_singleton_self _))

private def antecedent : Formula language [.raw,.raw,.cls,.num] [] :=
  .imp (.rel .member (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil)))
    (.rel .belongs (.cons (.bvar .here) (.cons (.bvar (.there (.there .here))) .nil)))

private def consequence : Formula language [.raw,.cls,.num] [] :=
  .imp (.forallE .raw antecedent)
    (.rel .belongs (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil)))

private def guarded : Formula language [.cls,.num] [] :=
  .imp (.forallE .raw consequence)
    (.rel .belongs (.cons (nu (.bvar (.there .here))) (.cons (.bvar .here) .nil)))

def guard : Formula language [.num] [] := .forallE .cls guarded

abbrev atNum (m n : Nat) : Tuple m [.num] := cons (.number n) (empty m)
abbrev rawType (m n : Nat) : Ty m := read guard (atNum m n) (empty m)
abbrev ticket (x : Obj m) : Ty m := .bel x (key m)
abbrev receipt (m n : Nat) := ticket (num m n)
abbrev kernel (m n : Nat) : Tuple m [.cls,.num] := cons (key m) (atNum m n)
abbrev pred (n : Nat) (x : Obj m) : Ty m :=
  .all .raw antecedent (cons x (kernel m n)) (empty m)
abbrev step (n : Nat) (x : Obj m) : Ty m :=
  .arr (pred n x) (ticket x)
abbrev prog (m n : Nat) : Ty m := .all .raw consequence (kernel m n) (empty m)
abbrev goal (m n : Nat) : Ty m := .arr (prog m n) (receipt m n)
abbrev link (m i : Nat) : Ty m :=
  .arr (.mem (num m i) (num m (i+1))) (receipt m i)

theorem pred_read (n i : Nat) :
    read antecedent (cons (num m i) (cons (num m (i+1)) (kernel m n))) (empty m) = link m i := rfl
theorem step_read (n : Nat) (x : Obj m) :
    read consequence (cons x (kernel m n)) (empty m) = step n x := rfl
theorem goal_read (n : Nat) :
    read guarded (kernel m n) (empty m) = goal m n := by
  rw [guarded, MoveLive.read, MoveLive.read, MoveLive.read]
  rw [slot_eval _ _ _ (by rfl),slot_eval _ _ _ (by rfl)]
  rfl

theorem nilMap (A : BinaryFamily) (fs : List Nat) :
    Eq (α := Tuple m []) ((env A m []).act fs (empty m)) (empty m) := by
  funext s j; cases j

theorem numMap (A : BinaryFamily) (fs : List Nat) (n : Nat) :
    Eq (α := Tuple m [.num]) ((env A m _).act fs (atNum m n)) (atNum m n) := by
  funext s j
  cases j with | here => rfl | there j => cases j

theorem kernelMap (A : BinaryFamily) (fs : List Nat) (n : Nat) :
    Eq (α := Tuple m [.cls,.num]) ((env A m _).act fs (kernel m n)) (kernel m n) := by
  funext s j
  cases j with
  | here => exact key_move A fs
  | there j => cases j with | here => rfl | there j => cases j

theorem step_map (A : BinaryFamily) (fs : List Nat) (n : Nat) (x : Obj m) :
    (step n x).map A fs = step n (rename A fs x) := by
  unfold step pred ticket
  rw [Ty.map,Ty.map,Ty.map,cons_map,kernelMap,nilMap,key_move]

theorem ticketFixed (A : BinaryFamily) (i : Nat) : Fixed A (receipt m i) := by
  intro fs
  unfold receipt ticket
  rw [Ty.map,key_move]; rfl

theorem contFixed (h : Fixed A S) : Fixed A (.kont S) := by
  intro fs; rw [Ty.map,h]

theorem linkFixed (A : BinaryFamily) (i : Nat) : Fixed A (link m i) := by
  intro fs
  unfold link
  rw [Ty.map,ticketFixed A i fs]; rfl

theorem predFixed (A : BinaryFamily) (n i : Nat) : Fixed A (pred n (num m i)) := by
  intro fs
  unfold pred
  rw [Ty.map,cons_map,kernelMap,nilMap]; rfl

theorem progFixed (A : BinaryFamily) (n : Nat) : Fixed A (prog m n) := by
  intro fs
  unfold prog
  rw [Ty.map,kernelMap,nilMap]

theorem goalFixed (A : BinaryFamily) (n : Nat) : Fixed A (goal m n) := by
  intro fs
  unfold goal
  rw [Ty.map,progFixed A n fs,ticketFixed A n fs]

theorem guardFixed (A : BinaryFamily) (n : Nat) : Fixed A (rawType m n) := by
  intro fs
  unfold rawType guard
  rw [read_map,numMap,nilMap]

private theorem issue {x : Obj m} {v : Cell}
    (ok : Timely s.budget.val x) (k : E s (.kont (ticket x)) v) : Plan A E s := by
  apply Plan.ask
  intro G _ old observation
  exact .call (old _ _ _ k) (.ret (observation.tick ok))

private theorem successor {k u : Cell} (wide : 10 ≤ V)
    (reserve : Reserve A 3 s) (valid : E s (receipt m i) u)
    (caller : E s (.kont (receipt m (i+1))) k) : Plan A E s := by
  apply Plan.ask
  intro G keep old observe
  have now := observe.readTick (old _ _ _ valid) i rfl
  let Id := Ty.arr (receipt m 0) (receipt m 0)
  refine install (L := 0) (R := 0) (caps := []) (S := Id) reserve
    (le_trans (by decide : 3 ≤ 10) wide) trivial keep (by simp) ?_ ?_
  · intro fs w G _ _ _ args supplied
    unfold Id at supplied
    rw [Ty.map] at supplied
    cases supplied with
    | imp arg cont => exact .call cont (.ret arg)
  · intro f t H _ drop rows _ _ later _ _
    have paid := Fin.lt_def.mp drop
    exact issue (x := num m (i+1)) (A := A) (fun j eq => by
      have h : i + 1 = j := ScopeSupportFibres.Name.numeral.inj (Value.raw.inj eq)
      omega) (later _ _ _ (carried keep (old _ _ _ caller) (contFixed (ticketFixed A _)) rows))

private theorem sendLiteral {k v : Cell} (wide : 10 ≤ V) (money : Reserve A 6 s)
    (keep : Keeps A E) (g : E s (link m i) v)
    (caller : E s (.kont (receipt m (i+1))) k) : Plan A E s := by
  refine installOne (S := .kont (receipt m i)) (L := 0) (R := 3) money
    (le_trans (by decide : 2 ≤ 10) wide) trivial keep caller ?_ ?_
  · intro fs w G reserve _ captured args supplied
    rw [contFixed (ticketFixed A _) fs] at captured supplied
    cases supplied with
    | ret arg => exact successor wide reserve arg captured
  · intro f t G _ _ rows _ _ old _ k'
    apply Plan.ask
    intro H _ later observe
    exact .call (later _ _ _ (old _ _ _ (carried keep g (linkFixed A i) rows)))
      (.imp (observe.lit (Nat.lt_succ_self _)) (later _ _ _ k'))

private theorem askPred {n : Nat} {k p : Cell} (wide : 10 ≤ V) (money : Reserve A 9 s)
    (keep : Keeps A E) (prev : E s (pred n (num m (i+1))) p)
    (caller : E s (.kont (receipt m (i+1))) k) : Plan A E s := by
  refine installOne (S := .kont (link m i)) (L := 0) (R := 6) money
    (le_trans (by decide : 4 ≤ 10) wide) trivial keep caller ?_ ?_
  · intro fs w G reserve ok captured args supplied
    rw [contFixed (ticketFixed A _) fs] at captured
    rw [contFixed (linkFixed A i) fs] at supplied
    cases supplied with
    | ret arg => exact sendLiteral wide reserve ok arg captured
  · intro f t G _ _ rows _ _ old _ k'
    have pre := old _ _ _ (carried keep prev (predFixed A n _) rows)
    exact .call pre (.spec (num m i) (by intro p h; cases h) k')

private theorem stepBody {n : Nat} {x : Obj m} (wide : 10 ≤ V) (money : Reserve A 9 s)
    (keep : Keeps A E) {args} (supplied : Supply E s (step n x) args) :
    Plan A E s := by
  cases supplied with
  | imp prev caller =>
    by_cases positive : ∃ i, x = num m (i+1)
    · obtain ⟨i,rfl⟩ := positive
      exact askPred wide money keep prev caller
    · apply issue (A := A) _ caller
      intro i eq
      cases i with
      | zero => exact (Nat.zero_add _).trans_lt s.inside
      | succ i => exact False.elim (positive ⟨i,eq⟩)

/-- The test itself has constant cost. The formal argument can be a
numeral of any size, or a fresh name supplied after any transport. -/
theorem progress {n : Nat} (wide : 10 ≤ V) (money : Reserve A 12 s)
    (keep : Keeps A E) {args} (supplied : Supply E s (prog m n) args) :
    Plan A E s := by
  obtain ⟨x,k,rfl,live,caller⟩ := supplied.universal
  have hx : Within (s.coords 0) x := live
  change E s (.kont (step n x)) k at caller
  have height : (step n x).rank = 6 := by rfl
  refine install (S := step n x) (caps := []) (L := 0) (R := 9) money
    (height.le.trans (le_trans (by decide : 6 ≤ 10) wide)) trivial keep (by simp) ?_ ?_
  · intro fs w G reserve ok _ args input
    rw [step_map] at input
    exact stepBody wide reserve ok input
  · intro f t G _ _ rows low _ old _ val
    have moved := keep.move (fs := [f]) (t := t) caller (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    rw [Ty.map,step_map] at moved
    have eq : rename A [f] x = x := by
      apply Within.fix hx
      exact low
    rw [eq] at moved
    exact .call (old _ _ _ moved) (.ret val)

private theorem useProgress {n : Nat} {p v : Cell} {P : Ty m}
    (wide : 10 ≤ V) (money : Reserve A 15 s) (keep : Keeps A E)
    (val : E s (goal m n) p) (proof : E s P v)
    (bad : n < m → Negative P) : Plan A E s := by
  refine install (S := prog m n) (L := 3) (R := 12) (caps := []) money
    (le_trans (by decide : 8 ≤ 10) wide) trivial keep (by simp) ?_ ?_
  · intro fs w G reserve ok _ args input
    rw [progFixed A n fs] at input
    exact progress wide reserve ok input
  · intro f t G reserve _ rows _ ok old k pr
    have val' := old _ _ _ (carried keep val (goalFixed A n) rows)
    have proof' := old _ _ _ (keep.move (fs := [f]) (t := t) proof
      (fun j _ => rows j (Nat.le_of_lt_succ j.isLt)))
    refine installOne (S := .kont (receipt m n)) (L := 0) (R := 0) reserve
      (le_trans (by decide : 2 ≤ 10) wide) trivial ok proof' ?_ ?_
    · intro fs u H _ _ captured args input
      rw [contFixed (ticketFixed A n) fs] at input
      cases input with
      | ret token =>
        apply Plan.ask
        intro J _ later observe
        have range := observe.readTick (later _ _ _ token) n rfl
        exact .reject (later _ _ _ captured) (by simpa only [Negative,verdict_map] using (bad (by omega)))
    · intro a u H _ _ route _ _ later _ k'
      exact .call (later _ _ _ (carried ok val' (goalFixed A n) route))
        (.imp (later _ _ _ (carried ok pr (progFixed A n) route)) k')

/-- Specialising literal heredity at the test class consumes constant
reserve, independently of the delivered numeral and the arithmetic type. -/
theorem testGuard {n : Nat} {p v : Cell} {P : Ty m}
    (wide : 10 ≤ V) (money : Reserve A 18 s) (keep : Keeps A E)
    (val : E s (rawType m n) p) (proof : E s P v)
    (bad : n < m → Negative P) : Plan A E s := by
  refine installOne (S := .kont (goal m n)) (L := 0) (R := 15) money
    (le_trans (by decide : 10 ≤ 10) wide) trivial keep proof ?_ ?_
  · intro fs w G reserve ok captured args input
    rw [contFixed (goalFixed A n) fs] at input
    cases input with
    | ret arg =>
      have moved : n < m → Negative (P.map A fs) := by
        intro hn
        simpa only [Negative,verdict_map] using (show Negative _ from bad hn)
      exact useProgress wide reserve ok arg captured moved
  · intro f t G _ _ rows _ _ old k caller
    have h := old _ _ _ (carried keep val (guardFixed A n) rows)
    apply Plan.call (args := [k]) h
    have live : Live t (key m) := by intro _ j; cases j
    refine Supply.spec (key m) live ?_
    change G t (.kont (read guarded (kernel m n) (empty m))) k
    rw [goal_read]
    exact caller

/-- The number-sort conclusion with its hereditary guard retained. -/
def package (p : Formula language [.num] []) : Sentence language :=
  .existsE .num (.conj guard p)

def result (m : Nat) (p : Formula language [.num] []) := read (package p) (empty m) (empty m)

/-- The producer sees only an ordinary continuation for the guarded
existential. The program has to run in any frame supplying that reference. -/
def Producer (A : BinaryFamily) (m V L : Nat) (C : Base m V → Prop) (p : Formula language [.num] []) : Prop :=
  ∀ (s : Base m V) (E : Evidence m V), Keeps A E → Reserve A L s → C s →
    ∀ k, E s (.kont (result m p)) k → ∃ op xs, Checked A Only E s op xs

theorem tester (p : Formula language [.num] []) (wide : 10 ≤ V)
    (money : Reserve A 18 s) {k} (value : E s (result m p) k)
    (no : ∀ n, n < m → Negative (read p (atNum m n) (empty m))) : Plan A E s := by
  apply Plan.ask
  intro G keep old obs
  obtain ⟨n,_,pair⟩ := obs.witness (old _ _ _ value)
  cases n with
  | number n =>
    obtain ⟨_,_,evidence,proof⟩ := obs.pair pair
    exact testGuard wide money keep (n := n) evidence proof (no n)

/-- A single saved tester consumes eighteen reserve points. The final
cut costs three more above the larger of the two requirements. -/
theorem bounded {p : Formula language [.num] []} {C : Base m V → Prop} (wide : 12 ≤ V)
    (room : formulaRank p + 1 ≤ V)
    (money : Reserve A (cutCost L 18) s) (supply : C s)
    (preserve : ∀ {u t : Base m V} {fs}, C u → Rows A fs u t V → C t)
    (body : Producer A m V L C p) :
    ∃ n, n < m ∧ ¬ Negative (read p (atNum m n) (empty m)) := by
  by_contra! no
  have height : (Ty.kont (result m p)).rank ≤ V := by
    unfold result
    rw [Ty.rank,read_rank]
    change max 0 (max 11 (formulaRank p)) + 1 ≤ V
    omega
  apply sound (s := s) (A := A) le_rfl
  refine install (S := .kont (result m p)) (caps := []) money height trivial
    (timedKeeps A _) (by simp) ?_ ?_
  · intro fs w G paid _ _ args supplied
    unfold result at supplied
    rw [Ty.map,read_map,nilMap] at supplied
    cases supplied with
    | ret val => exact tester p (by omega) paid val no
  · intro f t G paid _ rows _ keep _ k caller
    obtain ⟨op,xs,certified⟩ := body t G keep paid (preserve supply rows) k caller
    exact .native certified

end Q5Bounds.Q5.Lower.Clock
