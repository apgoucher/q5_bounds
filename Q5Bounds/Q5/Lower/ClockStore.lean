import Q5Bounds.Q5.Lower.ClockPlan

/-! Timed values are inductive. A receipt contains a reference to
one previously certified cell. The body of a function is checked with
formal inputs, using a separate relation that never unfolds Timed. -/
namespace Q5Bounds.Q5.Lower.Clock
open LaverWA0 LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through through_mono through_gap_iff)
open MoveEntryOwner (Obj Tuple Value Within env rename obj)
open MovePullFunding (Base)
open MoveEntryReserve (Image Paid image)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)
open MoveEntryDecoder (Decoded VectorAt moved)
open MoveStructuralCutTransport (Program)

variable {m V : Nat} {A : BinaryFamily} {d : Nat} {s t : Base m V} {S : Ty m}
    {fs : List Nat} {x c : Obj m} {v : Cell}

open MoveLiveNest (IsSmallAt guardAt_outer guardAt_nested nested)

inductive Timed (A : BinaryFamily) {m V : Nat} (d : Nat) : Evidence m V where
  | fn {s u : Base m V} {S : Ty m} {body : Op} {caps : Caps m} {stamp : Nat} {j : Fin (V+1)}
      (mode : Callable S) (rank : j.val = S.rank) (slot : Entry s u j)
      (kept : ∀ z ∈ caps, Timed A d u z.1 z.2)
      (checked : ∀ gs w, Image A gs u w →
        ∀ G : Evidence m V, Keeps A G →
        (∀ z ∈ caps, G w (z.1.map A gs) z.2) →
        ∀ args, Supply G w (S.map A gs) args → Plan A G w) :
      Timed A d s S (.fn stamp body (cells caps))
  | tick {s : Base m V} {x : Obj m} :
      Timely d x → Timed A d s (.bel x (key m)) .fact
  | refl {s : Base m V} {B F : Ctx} {p : Formula language B F} {β : Tuple m B} {σ : Tuple m F} :
      Atom A (.suspended p β σ) → Timed A d s (.suspended p β σ) .fact
  | arith {s : Base m V} {T : Ty m} : Positive T → Timed A d s T .arith
  | pair {s : Base m V} {S T : Ty m} {v w : Cell} :
      Timed A d s S v → Timed A d s T w → Timed A d s (.pair S T) (.pair v w)
  | left {s : Base m V} {S T : Ty m} {v : Cell} :
      Timed A d s S v → Timed A d s (.either S T) (.left v)
  | right {s : Base m V} {S T : Ty m} {w : Cell} :
      Timed A d s T w → Timed A d s (.either S T) (.right w)
  | witness {s : Base m V} {B F : Ctx} {i : Kind} {p : Formula language (i::B) F}
      {β : Tuple m B} {σ : Tuple m F} {v : Cell} (y : Value m i) :
      Live s y → Timed A d s (read p (cons y β) σ) v →
      Timed A d s (.someValue i p β σ) (.witness v)
  | classTicket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords (high V)) (rows : ClassSaved A q (formulaRank D) u b)
      (owner : Within (s.coords (high V)) (classKey q D σ))
      (live : Within (s.coords 0) x) (field : Timed A d u (payload D σ x) v) :
      Timed A d s (.bel x (classKey q D σ)) (.token stamp v)
  | ticket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F} {q : VectorAt m V}
      {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords 0) (rows : Decoded A q (formulaRank D) u b)
      (owner : ∀ i, q i < s.coords 0)
      (guard : Within (q 0) x) (field : Timed A d u (payload D σ x) v) :
      Timed A d s (.mem x (.marked q D σ)) (.token stamp v)
  | nestedTicket {s u : Base m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
      {q : VectorAt m V} {p : Position m} {x : Obj m} {stamp b : Nat} {v : Cell}
      (past : u.budget < s.coords 0) (rows : MoveLiveNest.Saved A p q (formulaRank D) u b)
      (owner : Within (s.coords 0) (nested p q D σ))
      (guard : Within p x) (field : Timed A d u (payload D ((env A m F).act [b] σ) x) v) :
      Timed A d s (.mem x (nested p q D σ)) (.token stamp v)
  | literal {s : Base m V} {i j : Nat} (lt : i < j) :
      Timed A d s (.mem (.raw (.numeral i)) (.raw (.numeral j))) (.numeral i j)
  | bound {s : Base m V} {x c : Obj m} {v : Cell}
      (receipt : Timed A d s (.mem x c) v) : Timed A d s (.small x c) (.mark v)
  | fact {s : Base m V} {x c : Obj m} :
      IsSmallAt V x c → Within (s.coords 0) c → Timed A d s (.small x c) .fact

theorem Timed.keep (a : Timed A d s S v) (rows : Rows A fs s t S.rank) :
    Timed A d t (S.map A fs) v := by
  induction a generalizing t with
  | @fn s u S body caps stamp j mode rank slot kept checked ih =>
    have safe : (through A fs u.budget).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs slot.edge.le)
      rw [← rows j rank.le]
      exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image u fs safe
    let caps' : Caps m := caps.map (fun z => (z.1.map A fs,z.2))
    have ec : cells caps' = cells caps := by simp [cells,caps',Function.comp_def]
    have slot' : Entry t w j := by
      constructor
      · rw [eq.budget,rows j rank.le]
        exact (through_gap_iff A fs slot.edge).2 safe
      · intro i hi
        rw [rows i ((Fin.le_def.mp hi.le).trans rank.le),eq.row,slot.low i hi]
    rw [← ec]
    apply Timed.fn (mode.carry A fs) (rank.trans (Ty.rank_map ..).symm)
      slot'
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact ih v hv (fun i _ => eq.row i)
    · intro gs dest moved G keep cap args supplied
      apply checked (gs ++ fs) dest (eq.thenMap moved) G keep _ args
      · rw [Ty.map_append]; exact supplied
      · intro z hz
        rw [Ty.map_append]
        exact cap _ (List.mem_map_of_mem (f := fun v : Ty m × Cell => (v.1.map A fs,v.2)) hz)
  | tick h =>
    rw [Ty.map,key_move]
    exact .tick (h.move A fs)
  | refl h => exact .refl (h.keep fs)
  | arith h => exact .arith (h.keep A fs)
  | pair _ _ ih jh =>
    exact .pair (ih (fun j l => rows j (l.trans (Nat.le_max_left ..))))
      (jh (fun j l => rows j (l.trans (Nat.le_max_right ..))))
  | left _ ih => exact .left (ih (fun j l => rows j (l.trans (Nat.le_max_left ..))))
  | right _ ih => exact .right (ih (fun j l => rows j (l.trans (Nat.le_max_right ..))))
  | @witness s B F i p β σ v y live _ ih =>
    change Rows A fs s t (max (sortRank i) (formulaRank p)) at rows
    apply Timed.witness (MoveEntryOwner.rename A fs y)
    · exact live.move rows (Nat.le_max_left ..)
    · have moved := ih (t := t) (by
        rw [read_rank]
        exact fun j hj => rows j (hj.trans (Nat.le_max_right ..)))
      rw [read_map,cons_map] at moved
      exact moved
  | @classTicket s u F D σ q x stamp b v past decoded owner live field ih =>
    have top := rows (high V) (Nat.min_le_left 1 V)
    have room : (through A fs (s.coords (high V))).val < m := by
      rw [← top]
      exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
    have under := Nat.lt_of_le_of_lt (through_mono A fs past.le) room
    obtain ⟨w,eq⟩ := image (A := A) u fs under
    have update := ih (t := w) (fun j _ => eq.row j)
    rw [payload_map] at update
    rw [Ty.map,classKey_map]
    refine Timed.classTicket (u := w) ?_ (decoded.keep (fun j _ => eq.row j)) ?_
      (rows.live (X := obj A m) (x := x) live) update
    · rw [eq.budget,top]
      exact (through_gap_iff A fs past).2 under
    · rw [top,← classKey_map]
      exact Within.keep (A := A) (x := classKey q D σ) (p := s.coords (high V)) owner fs room
  | @ticket s u F D σ q x stamp b v past decoded owner guard field ih =>
    have under {p : Position m} (lt : p < s.coords 0) : (through A fs p).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs lt.le)
      rw [← rows 0 (by exact le_rfl)]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image (A := A) u fs (under past)
    have update := ih (t := w) (fun i _ => eq.row i)
    rw [payload_map] at update
    apply Timed.ticket (u := w) (q := moved A fs q) _
      (decoded.keep (fun i _ => eq.row i)) _ (guard.keep fs (under (owner 0))) update
    · rw [eq.budget,rows 0 (by exact le_rfl)]
      exact (through_gap_iff A fs past).2 (under past)
    · intro i
      rw [rows 0 (by exact le_rfl)]
      exact (through_gap_iff A fs (owner i)).2 (under (owner i))
  | @nestedTicket s u F D σ q p x stamp b v past decoded owner guard field ih =>
    have zero := rows 0 (show 0 ≤ 0 from le_rfl)
    have under {z : Position m} (lt : z < s.coords 0) : (through A fs z).val < m := by
      apply Nat.lt_of_le_of_lt (through_mono A fs lt.le)
      rw [← zero]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
    obtain ⟨w,eq⟩ := image (A := A) u fs (under past)
    have update := ih (t := w) (fun i _ => eq.row i)
    rw [payload_map A fs D ((env A m F).act [b] σ) x] at update
    have own : Within (t.coords 0) (rename A fs (nested p q D σ)) :=
      rows.live (X := obj A m) (x := nested p q D σ) owner
    rw [MoveLiveNest.rename_nested] at own
    rw [Ty.map,MoveLiveNest.rename_nested]
    refine Timed.nestedTicket (u := w) ?_ (decoded.keep (fun i _ => eq.row i)) own
      (guard.keep fs (under (MoveLiveNest.guardAt_live owner guardAt_nested))) ?_
    · rw [eq.budget,zero]
      exact (through_gap_iff A fs past).2 (under past)
    · have same := MoveLiveNest.env_rebase A fs b σ
      exact Eq.mp (congrArg (fun τ : Tuple m F => Timed A d w (payload D τ (rename A fs x)) v)
        same.symm) update
  | literal h => exact .literal h
  | bound _ ih => exact .bound (ih rows)
  | @fact s x c h live =>
    exact .fact (h.keep live rows) (rows.live (X := obj A m) (x := c) live)

theorem Timed.ofAtom (h : Atom A S) : Timed A d s S .fact := by
  have eq := h.actual []
  rw [Ty.map_nil] at eq
  cases S with
  | suspended => exact .refl h
  | _ => exact False.elim (eq.elim id id)

theorem Timed.dormant {B F : Ctx} {p : Formula language B F} {β : Tuple m B} {σ : Tuple m F}
    (h : Timed A d s (.suspended p β σ) v) :
    Atom A (.suspended p β σ) ∨ Positive (.suspended p β σ) := by
  generalize e : Ty.suspended p β σ = W at *
  cases h with
  | fn mode => subst W; exact False.elim mode
  | arith pos => exact .inr pos
  | refl yes => exact .inl yes
  | _ => contradiction

/-- Recheck a slot at an equivalent signature. No cell, stamp or capture
is replaced. A stored procedure takes the converted arguments back to
its declared type, even at a later image of the allocation. -/
theorem Timed.convert (h : Timed A d s S v) {T : Ty m} (eq : Conv A S T) : Timed A d s T v := by
  induction h generalizing T with
  | @fn s u S body caps stamp j mode rank slot kept checked _ =>
    have mode' : Callable T := by cases eq <;> exact mode
    refine Timed.fn mode' (rank.trans eq.rank) slot kept ?_
    intro gs w image G keep known args supply
    exact checked gs w image G keep known args (supply.convert keep (eq.map gs).symm)
  | tick h => cases eq; exact .tick h
  | refl h => exact .ofAtom (h.convert eq)
  | arith given =>
    exact .arith (by simpa only [Positive,← eq.sign] using given)
  | pair l r ih jh =>
    cases eq with
    | same => exact .pair l r
    | pair a b => exact .pair (ih a) (jh b)
  | left l ih =>
    cases eq with
    | same => exact .left l
    | either a _ => exact .left (ih a)
  | right r ih =>
    cases eq with
    | same => exact .right r
    | either _ b => exact .right (ih b)
  | @witness s B F i p β σ v y live value ih =>
    generalize e : Ty.someValue i p β σ = W at eq
    cases eq with
    | same => rw [← e]; exact .witness y live value
    | @someValue _ _ _ _ _ _ _ b d _ _ _ _ inst =>
      simp only [Ty.someValue.injEq] at e
      obtain ⟨rfl,rfl,rfl,ep,eb,ed⟩ := e
      cases eq_of_heq ep
      have same : Eq (α := Ty m) (read p (cons y b) d) (read p (cons y β) σ) :=
        congrArg₂ (fun z w => read p (cons y z) w) (eq_of_heq eb).symm (eq_of_heq ed).symm
      have q := inst [] y
      simp only [atBody_nil,same] at q
      exact .witness y live (ih q)
    | kont | arr | pair | either | all | suspended => contradiction
  | classTicket a b c d e => cases eq; exact .classTicket a b c d e
  | ticket a b c d e => cases eq; exact .ticket a b c d e
  | nestedTicket a b c d e => cases eq; exact .nestedTicket a b c d e
  | literal a => cases eq; exact .literal a
  | bound a => cases eq; exact .bound a
  | fact h live => cases eq; exact .fact h live

theorem timedKeeps (A : BinaryFamily) (d : Nat) : Keeps (m := m) (V := V) A (Timed A d) :=
  ⟨fun h rows => h.keep rows,fun h eq => h.convert eq⟩

theorem smallness (h : Timed A d s (.mem x c) v) : IsSmallAt V x c := by
  cases h with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_mem h).elim
  | ticket _ _ _ mark => exact .inr ⟨_,guardAt_outer,mark⟩
  | nestedTicket _ _ _ mark => exact .inr ⟨_,guardAt_nested,mark⟩
  | literal lt => exact .inl ⟨_,_,rfl,rfl,lt⟩

/-- A smallness operand can come from a receipt or a scope fact. -/
theorem Timed.isSmall (h : Timed A d s (.small x c) v) : IsSmallAt V x c := by
  cases h with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_small h).elim
  | bound token => exact smallness token
  | fact h _ => exact h



/-- A lower remaining budget validates all old cells. In particular it
does not weaken or replace the saved entry of any callback. -/
theorem Timed.weaken {e : Nat} (h : Timed A d s S v) (le : e ≤ d) : Timed A e s S v := by
  induction h with
  | fn mode rank slot _ checked ih => exact .fn mode rank slot ih checked
  | tick yes =>
    apply Timed.tick
    intro i eq
    exact (Nat.add_le_add_left le i).trans_lt (yes i eq)
  | refl h => exact .refl h
  | arith h => exact .arith h
  | pair _ _ ih jh => exact .pair ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | witness y live _ ih => exact .witness y live ih
  | classTicket a b c d _ ih => exact .classTicket a b c d ih
  | ticket a b c d _ ih => exact .ticket a b c d ih
  | nestedTicket a b c d _ ih => exact .nestedTicket a b c d ih
  | literal lt => exact .literal lt
  | bound _ ih => exact .bound ih
  | fact h live => exact .fact h live

/-- At the distinguished class key, ordinary tickets and arithmetic
constants are impossible. This is the only source of a numerical bound. -/
theorem Timed.clock (h : Timed A d s (.bel x (key m)) v) : Timely d x := by
  generalize eq : key m = c at h
  cases h with
  | fn mode => exact False.elim mode
  | arith h => exact (positive_bel h).elim
  | tick h => exact h
  | classTicket => unfold key classKey at eq; cases eq

theorem test (A : BinaryFamily) (s : Base m V) : Test (Timed A s.budget.val) s where
  tick := Timed.tick
  readTick := Timed.clock
  lit := Timed.literal
  pair := by
    intro S T v h
    cases h with
    | fn mode => exact False.elim mode
    | pair l r => exact ⟨_,_,l,r⟩
    | arith yes =>
      obtain ⟨l,r⟩ := positive_pair yes
      exact ⟨_,_,.arith l,.arith r⟩
  witness := by
    intro B F i p β σ v h
    generalize eq : Ty.someValue i p β σ = W at h
    cases h with
    | fn mode => subst W; exact False.elim mode
    | @witness _ _ _ _ _ b e _ y live value =>
      simp only [Ty.someValue.injEq] at eq
      obtain ⟨rfl,rfl,rfl,ep,eb,ed⟩ := eq
      cases eq_of_heq ep
      have same : Eq (α := Ty m) (read p (cons y b) e) (read p (cons y β) σ) :=
        congrArg₂ (fun z w => read p (cons y z) w) (eq_of_heq eb).symm (eq_of_heq ed).symm
      rw [same] at value
      exact ⟨y,_,value⟩
    | arith yes =>
      subst W
      obtain ⟨y,_,value⟩ := positive_someValue yes
      exact ⟨y,_,.arith value⟩
    | _ => contradiction

end Q5Bounds.Q5.Lower.Clock
