import Q5Bounds.Compiler.Substitution

/-! The decoder of a registered relation must have room for the
second image of every argument row. Its reserve includes a position
strictly between these images and the first unused row. This strict
gap survives renaming and permits a smaller full-width frame. -/
namespace LaverWA0.MoveLiveNest

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature act_strict_below_cap)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff rebase square)
open MoveEntryOwner (Tuple Within env)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (Credit)
open MoveEntryDecoder (VectorAt moved)
open MoveStructuralCutTransport (Program)
open MoveLive (high)

variable {m V r d : Nat} {A : BinaryFamily} {s t : Base m V} {q : VectorAt m V}
    {a : Nat} {fs : List Nat} {L : Program} {permit : List Nat → Prop} {F : Ctx}

structure Strong (A : BinaryFamily) (q : VectorAt m V) (r : Nat)
    (s : Base m V) (a : Nat) : Prop where
  crit : signature m a = (q 0).val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → s.coords i = move A m a (q i)
  spare : ∃ (j : Fin (V+1)) (b : Position m), j.val = r+2 ∧ b < s.coords j ∧
    ∀ i : Fin (V+1), i.val ≤ r+1 → move A m a (s.coords i) < b

theorem Strong.handle (h : Strong A q r s a) (le : d ≤ r) :
    Handle A (q 0) q d s a := by
  obtain ⟨j,b,rank,lt,room⟩ := h.spare
  exact ⟨h.crit,fun i hi => h.row i (hi.trans (Nat.succ_le_succ le)),
    j,by omega,(room 0 (Nat.zero_le _)).trans lt⟩

theorem Strong.keep (h : Strong A q r s a) (rows : Rows A fs s t V) :
    Strong A (moved A fs q) r t (rebase A m fs a) := by
  have low := (h.handle le_rfl).keep rows
  refine ⟨low.crit,low.row,?_⟩
  obtain ⟨j,b,rank,lt,room⟩ := h.spare
  have interior : (through A fs b).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono A fs lt.le)
    rw [← rows j (Nat.le_of_lt_succ j.isLt)]
    exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside
  refine ⟨j,through A fs b,rank,?_,?_⟩
  · rw [rows j (Nat.le_of_lt_succ j.isLt)]
    exact (through_gap_iff A fs lt).mpr interior
  · intro i hi
    rw [rows i (Nat.le_of_lt_succ i.isLt),square]
    exact (through_gap_iff A fs (room i hi)).mpr
      (Nat.lt_of_le_of_lt (through_mono A fs (room i hi).le) interior)

/-- The proof and the caller take different routes into one frame.
Rows beyond the common prefix each move down by one, using the gap
at the first unused row. The restored frame keeps the full width. -/
theorem Strong.relay (h : Strong A q r s a) :
    ∃ t, t.budget < s.budget ∧ Rows A [a] s t (r+1) ∧
      Rows A [(A m).mul a a] s t (r+1) := by
  obtain ⟨j,b,rank,lt,room⟩ := h.spare
  have past : b.val < s.budget.val := lt.trans_le ((s.rows j).trans s.bounded)
  have highRow (i : Fin (V+1)) (hi : ¬i.val ≤ r+1) : b.val < (s.coords i).val :=
    lt.trans_le (s.ordered.monotone (Fin.le_def.mpr (by omega)))
  let z (i : Fin (V+1)) : Nat :=
    if i.val ≤ r+1 then (move A m a (s.coords i)).val else (s.coords i).val - 1
  have bounded (i) : z i < s.budget.val := by
    unfold z
    split
    · exact (room i (by assumption)).trans past
    · have hb : (s.coords i).val ≤ s.budget.val := (s.rows i).trans s.bounded
      omega
  have ordered : StrictMono z := by
    intro i k ik
    have less : i.val < k.val := ik
    have prev : (s.coords i).val < (s.coords k).val := s.ordered ik
    by_cases hk : k.val ≤ r+1
    · unfold z
      rw [if_pos (show i.val ≤ r+1 by omega),if_pos hk]
      exact act_strict_below_cap A m a _ _ prev
        (Nat.lt_trans (Nat.lt_trans (room k hk) past) s.inside)
    · have bk := highRow k hk
      unfold z
      rw [if_neg hk]
      split
      · have bi : (move A m a (s.coords i)).val < b.val := room i (by assumption)
        omega
      · have bi := highRow i (by assumption)
        omega
  let bound : Position m := ⟨s.budget.val-1,by omega⟩
  have drop : bound < s.budget := by change s.budget.val-1 < s.budget.val; omega
  let t : Base m V := ⟨bound,bound,fun i => ⟨z i,(bounded i).trans s.budget.isLt⟩,
    fun i => Nat.le_sub_one_of_lt (bounded i),fun _ _ l => ordered l,le_rfl,Nat.lt_trans drop s.inside⟩
  have left : Rows A [a] s t (r+1) := by
    intro i hi
    apply Fin.ext
    change z i = (move A m a (s.coords i)).val
    exact if_pos hi
  refine ⟨t,drop,left,?_⟩
  intro i hi
  rw [left i hi,h.row i hi]
  exact (square A [a] a (q i)).symm

end LaverWA0.MoveLiveNest

/-! A book for the fragment with raw declarations and smallness marks.
A declaration exports three programs at every future site. The caller
may supply a member that did not exist when the record was issued. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value Within Obj env rename)
open MoveEntryReserve (idle)
open MoveEntryPort (Rows)
open MovePullFunding (Base)
open ScopeSupportFibres (Position)
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveStructuralCutTransport (Program)

variable {m V : Nat} {s t : Base m V} {A : BinaryFamily} {Q : Obj m → Obj m → Prop}
    {S T : Ty m} {u c : Obj m} {L : Program} {op : Op}

theorem Produces.convert (h : Produces A Q s S L op) (eq : Conv A S T) :
    Produces A Q s T L op := by
  intro E k keep paid caller
  exact h E k keep paid (keep.convert caller (.kont eq.symm))

theorem Laws.convert (h : Laws A Q s u c S) (eq : Conv A S T) : Laws A Q s u c T :=
  ⟨h.1,h.2.1.convert (.arr .same eq),h.2.2.convert (.arr .same (.arr eq .same))⟩

namespace Source

local notation "tab" => Q5Bounds.tables
variable {F : Ctx} {i : Kind} {K : Book F} {Γ : Assumptions F}

def raw (x : Tuple m F) (t : Raw F) : Obj m := t.eval (dataEnv (empty m) x)

theorem raw_lift (x : Tuple m F) (y : Value m i) (t : Raw F) :
    raw (cons y x) (t.weakenFree i) = raw x t := by
  have eq : dataEnv (empty m) (cons y x) =
      (dataEnv (empty m) x).pushFree (sort := i) (show (dataModel m).Carrier i from y) :=
    Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)
  unfold raw
  rw [eq,FirstOrder.Term.eval_weakenFree]

open MoveLiveNest (IsSmallAt guardAt origin)
open MoveReserve (through)

def IsCut (V : Nat) (c : Obj m) : Prop :=
  ∃ p : Position m, guardAt V c = some p

/-- Active cutoffs have a public position at every width. A declaration
also supplies its membership laws once the width admits the decoder. -/
def IsOuter (V : Nat) (c : Obj m) : Prop :=
  ∃ (G : Ctx) (q : MoveEntryDecoder.VectorAt m V) (D : Desc G) (τ : Tuple m G),
    c = MoveLiveNest.nested (q 0) q D τ

theorem liveUpper {σ : Tuple m F} {s : Base m V} (h : (space m F).live σ s) :
    ∀ {j} (l : Variable F j), Within (s.coords (high V)) (σ l) :=
  fun l => Live.upper (h l)

/-- The relation travels before either argument is supplied. Its two
free slots are filled at the destination, identically on both routes. -/
def Agrees (V : Nat) (x : Tuple m F) (B : BinaryDesc F) (a : Nat) : Prop :=
  ∀ (β : Tuple m [.raw,.raw]) (E : Evidence m V) (t : Base m V) (v : Cell), Keeps tab E →
    E t (read B β ((space m F).act [MoveReserve.rebase tab m [a] a] x)) v →
    E t (read B β ((space m F).act [a] x)) v

def Registered (x : Tuple m F) (c : Obj m) (B : BinaryDesc F) (s : Base m V) : Prop :=
  IsOuter V c → ∃ (r a : Nat) (q : MoveEntryDecoder.VectorAt m V),
    MoveLiveNest.Strong tab q r s a ∧ formulaRank B ≤ r ∧ guardAt V c = some (q 0) ∧ Agrees V x B a

theorem registeredAt {x : Tuple m F} {q : MoveEntryDecoder.VectorAt m V}
    {D : Desc F} {B : BinaryDesc F} {r a : Nat}
    (key : MoveLiveNest.Strong tab q r s a) (le : formulaRank B ≤ r) :
    Registered ((space m F).act [a] x) (MoveLiveNest.nested (q 0) q D x) B s := by
  intro _
  refine ⟨r,a,q,key,le,MoveLiveNest.guardAt_nested,?_⟩
  intro β E t v _ sent
  have e := MoveLiveNest.env_rebase tab [a] a x
  exact Eq.mp (congrArg (fun τ : Tuple m F => E t (read B β τ) v) e) sent

theorem registeredLift {x : Tuple m F} {c : Obj m} {B : BinaryDesc F}
    (y : Value m i) (old : Registered x c B s) :
    Registered (cons y x) c (B.weakenFree i) s := by
  intro outer
  obtain ⟨r,a,q,key,le,guard,align⟩ := old outer
  refine ⟨r,a,q,key,?_,guard,?_⟩
  · have h := (read_lift tab B (cons c (cons c (empty m))) x y).rank
    rw [read_rank,read_rank] at h
    exact h.le.trans le
  intro β E t v keep sent
  let f := [a]
  let g := [MoveReserve.rebase tab m [a] a]
  have cv (fs : List Nat) : Conv tab
      (read (B.weakenFree i) β ((space m (i::F)).act fs (cons y x)))
      (read B β ((space m F).act fs x)) := by
    exact Eq.mpr (congrArg (fun τ : Tuple m (i::F) => Conv tab (read (B.weakenFree i) β τ)
      (read B β ((space m F).act fs x))) (cons_map tab fs y x))
      (read_lift tab B β ((space m F).act fs x) (rename tab fs y))
  exact keep.convert (align β E t v keep (keep.convert sent (cv g))) (cv f).symm

open MoveGraphRadiusKey (Key route)

def cls (x : Tuple m F) (g : Cls F) : Value m .cls := g.eval (dataEnv (empty m) x)

theorem cls_lift (x : Tuple m F) (y : Value m i) (g : Cls F) :
    cls (cons y x) (g.weakenFree i) = cls x g := by
  have eq : dataEnv (empty m) (cons y x) =
      (dataEnv (empty m) x).pushFree (sort := i) (show (dataModel m).Carrier i from y) :=
    Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)
  unfold cls
  rw [eq,FirstOrder.Term.eval_weakenFree]

def Graph (G : Value m .cls) (u v : Obj m) :=
  ∃ k : Key m, G = .graph k ∧ Edge tab k u v

def Total (V : Nat) (G : Value m .cls) (c : Obj m) :=
  ∀ u : Obj m, IsSmallAt V u c → ∃ v, Graph G u v

def Fixed (V : Nat) (G : Value m .cls) (c : Obj m) :=
  ∀ u : Obj m, IsSmallAt V u c → Graph G u u

def HoldsAt (x : Tuple m F) (s : Base m V) : Record F → Prop
  | .outer c => IsCut V (raw x c) ∧ IsOuter V (raw x c)
  | .pathCut c => IsCut V (raw x c)
  | .registered c B => Registered x (raw x c) B s
  | .small a c => IsSmallAt V (raw x a) (raw x c)
  | .declaration c D => IsCut V (raw x c) ∧
      (formulaRank D + 5 ≤ V → ∀ z : Obj m, Within (s.coords 0) z →
        Laws tab (fun _ _ => False) s z (raw x c) (payload D x z))
  | .graph g u v => Graph (cls x g) (raw x u) (raw x v)
  | .total g c => Total V (cls x g) (raw x c)
  | .fixes g c => Fixed V (cls x g) (raw x c)

def BookAt (K : Book F) (x : Tuple m F) (s : Base m V) : Prop :=
  ∀ fs (t : Base m V), Rows tab fs s t V →
    ∀ a ∈ K, HoldsAt ((space m F).act fs x) t a

/-- Only declarations supply an allocation site. A later argument or
a proof of smallness need not predate the reserve. -/
def site : Record F → Option (Raw F)
  | .declaration c _ | .outer c => some c
  | _ => none

def Origins (V : Nat) (x : Tuple m F) (fs : List Nat) : Book F → Prop
  | [] => True
  | a :: K => match site a with
    | some c => (∀ p, guardAt V (raw x c) = some p → origin tab p fs) ∧ Origins V x fs K
    | none => Origins V x fs K

theorem origins_iff {fs : List Nat} {x : Tuple m F} :
    Origins V x fs K ↔ ∀ a ∈ K, ∀ c, site a = some c →
      ∀ p, guardAt V (raw x c) = some p → origin tab p fs := by
  induction K with
  | nil => simp [Origins]
  | cons a K ih =>
    cases h : site a <;> simp [Origins,h,ih]

theorem any_move (x : Tuple m F) (fs : List Nat) {i : language.SortSymbol} (v : FirstOrder.Term language [] F i) :
    v.eval (dataEnv (empty m) ((space m F).act fs x)) = rename tab fs (v.eval (dataEnv (empty m) x)) := by
  exact (arg m v (valueTerm_all v)).commute fs x

theorem raw_move (x : Tuple m F) (fs : List Nat) (c : Raw F) :
    raw ((space m F).act fs x) c = rename tab fs (raw x c) := any_move x fs c

theorem cls_move (x : Tuple m F) (fs : List Nat) (g : Cls F) :
    cls ((space m F).act fs x) g = rename tab fs (cls x g) := any_move x fs g

def label : Record F → Option (Cls F)
  | .graph g _ _ | .total g _ | .fixes g _ => some g
  | _ => none

def Links (x : Tuple m F) (fs : List Nat) : Book F → Prop
  | [] => True
  | a :: K => match label a with
    | some g => (∀ k, cls x g = .graph k → ∃ j, k = route tab fs j) ∧ Links x fs K
    | none => Links x fs K

theorem links_iff {fs : List Nat} {x : Tuple m F} :
    Links x fs K ↔ ∀ a ∈ K, ∀ g, label a = some g →
      ∀ k, cls x g = .graph k → ∃ j, k = route tab fs j := by
  induction K with
  | nil => simp [Links]
  | cons a K ih =>
    cases h : label a <;> simp [Links,h,ih]

theorem keepLinks {fs gs hs : List Nat} {x : Tuple m F} (old : Links x fs K)
    (shift : ∀ j : Key m, ∃ i, route tab gs (route tab fs j) = route tab hs i) :
    Links ((space m F).act gs x) hs K := by
  apply links_iff.mpr
  intro a mem g lab k hit
  rw [cls_move] at hit
  cases eq : cls x g with
  | classOf => rw [eq] at hit; contradiction
  | graph b =>
    obtain ⟨j,rfl⟩ := links_iff.mp old _ mem g lab _ eq
    rw [eq] at hit
    exact Value.graph.inj hit ▸ shift j

theorem keepOrigin {fs gs : List Nat} {x : Tuple m F} (old : Origins V x fs K)
    {hs : List Nat} (lift : ∀ p : Position m, origin tab p fs → origin tab (through tab gs p) hs) :
    Origins V ((space m F).act gs x) hs K := by
  apply origins_iff.mpr
  intro a mem c occ p hit
  rw [raw_move,MoveLiveNest.guardAt_rename] at hit
  cases e : guardAt V (raw x c) with
  | none => simp [e] at hit
  | some z =>
    rw [e,Option.map_some] at hit
    exact Option.some.inj hit ▸ lift z (origins_iff.mp old a mem c occ z e)

def declarationContext (K : Book F) (m V : Nat) : Context (space m F) V where
  permit x fs := Origins V x fs K ∧ Links x fs K
  later x fs gs old := by
    refine ⟨keepOrigin old.1 ?_,keepLinks old.2 ?_⟩
    rintro _ ⟨p,rfl⟩
    exact ⟨p,by simp [through,List.foldr_append]⟩
    exact fun j => ⟨j,(List.foldr_append ..).symm⟩
  replay x fs ts old := by
    refine ⟨keepOrigin old.1 ?_,keepLinks old.2 ?_⟩
    rintro _ ⟨p,rfl⟩
    exact ⟨MovePullRowAlignment.post tab ts p,MovePullReplay.square tab fs ts p⟩
    exact MoveEntryPath.keySquare tab fs ts
  holds x s := BookAt K x s
  keep := by
    intro x s t fs _ old rows gs w next a member
    have chain : Rows tab (gs ++ fs) s w V := by
      intro j hj
      rw [next j hj,rows j hj]
      simp [MoveReserve.through,List.foldr_append]
    have ok := old (gs ++ fs) w chain a member
    simpa only [space,tupleSpace,env,MoveEntryOwner.rename_append] using ok

def declarations : Meaning where
  context := declarationContext
  emptyBook := by
    intro m V
    have e : (fun (x : (space m []).carrier) (s : Base m V) => BookAt [] x s) =
        (fun _ _ => True) := by
      funext x s
      simp [BookAt]
    have h : (fun (x : (space m []).carrier) fs => Origins V x fs [] ∧ Links x fs []) =
        (fun _ _ => True) := by funext x fs; simp [Origins,Links]
    unfold declarationContext Context.empty
    congr 1

theorem localFact {a : Record F} {x : Tuple m F} (book : BookAt K x s)
    (h : a ∈ K) : HoldsAt x s a := by
  have f := book [] s (fun _ _ => rfl) a h
  simpa only [space,tupleSpace,env,MoveEntryOwner.rename_nil] using f

theorem holds_lift {x : Tuple m F} {a : Record F} (y : Value m i) (old : HoldsAt x s a) :
    HoldsAt (cons y x) s (a.rename (VariableRenaming.weaken i)) := by
  have cut (c : Raw F) (h : IsCut V (raw x c)) : IsCut V (raw (cons y x) (c.weakenFree i)) := by
    rw [raw_lift]
    exact h
  cases a with
  | pathCut c => exact cut c old
  | outer c =>
    refine ⟨cut c old.1,?_⟩
    change IsOuter V (raw (cons y x) (c.weakenFree i))
    rw [raw_lift]
    exact old.2
  | registered c B =>
    change Registered (cons y x) (raw (cons y x) (c.weakenFree i)) (B.weakenFree i) s
    rw [raw_lift]
    exact registeredLift y old
  | small u c =>
    change IsSmallAt V (raw (cons y x) (u.weakenFree i)) (raw (cons y x) (c.weakenFree i))
    rw [raw_lift,raw_lift]
    exact old
  | declaration c D =>
    refine ⟨cut c old.1,?_⟩
    intro wide z live
    change Laws _ _ _ _ (raw (cons y x) (c.weakenFree i)) (payload (D.weakenFree i) (cons y x) z)
    rw [raw_lift]
    have cv := read_lift tab D (cons z (empty m)) x y
    have ranks := cv.rank
    rw [read_rank,read_rank] at ranks
    exact (old.2 (by rw [← ranks]; exact wide) z live).convert cv.symm
  | graph g u v =>
    change Graph (cls (cons y x) (g.weakenFree i)) (raw (cons y x) (u.weakenFree i))
      (raw (cons y x) (v.weakenFree i))
    rw [cls_lift,raw_lift,raw_lift]
    exact old
  | total g c =>
    change Total V (cls (cons y x) (g.weakenFree i)) (raw (cons y x) (c.weakenFree i))
    rw [cls_lift,raw_lift]
    exact old
  | fixes g c =>
    change Fixed V (cls (cons y x) (g.weakenFree i)) (raw (cons y x) (c.weakenFree i))
    rw [cls_lift,raw_lift]
    exact old

theorem liftLinks {fs : List Nat} {x : Tuple m F} (y : Value m i) (old : Links x fs K) :
    Links (cons y x) fs (liftBook i K) := by
  apply links_iff.mpr
  intro a found c occ p hit
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp found
  cases a with
  | total t | fixes t | graph t =>
    cases occ
    change cls (cons y x) (t.weakenFree i) = .graph p at hit
    rw [cls_lift] at hit
    exact links_iff.mp old _ mem t rfl p hit
  | _ => contradiction

theorem liftOrigins {fs : List Nat} {x : Tuple m F} (y : Value m i) (old : Origins V x fs K) :
    Origins V (cons y x) fs (liftBook i K) := by
  apply origins_iff.mpr
  intro a found c occ p hit
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp found
  cases a with
  | outer t | declaration t =>
    cases occ
    change guardAt V (raw (cons y x) (t.weakenFree i)) = some p at hit
    rw [raw_lift] at hit
    exact origins_iff.mp old _ mem t rfl p hit
  | _ => contradiction

theorem declarations_lift : Lift declarations := by
  intro F i K m V x s y _ _ book
  refine ⟨?_,fun _ h => ⟨liftOrigins y h.1,liftLinks y h.2⟩⟩
  intro fs t rows a found
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp found
  have f := book fs t rows a h
  have g := holds_lift (rename tab fs y) f
  exact (congrArg (fun z : Tuple m (i::F) => HoldsAt z t (a.rename (VariableRenaming.weaken i)))
    (cons_map tab fs y x)).symm ▸ g

open private LaverWA0.MoveLive.rawPair from Q5Bounds.Compiler.Types

theorem read_member (x : Tuple m F) (u c : Raw F) (hu : valueTerm u = true)
    (hc : valueTerm c = true) :
    (atForm m (member u c)).run x = .mem (raw x u) (raw x c) := by
  simp only [atForm,member,read,LaverWA0.MoveLive.rawPair,slot_eval _ _ u hu,slot_eval _ _ c hc]
  rfl

theorem read_below (x : Tuple m F) (u c : Raw F) (hu : valueTerm u = true)
    (hc : valueTerm c = true) :
    (atForm m (below u c)).run x = .small (raw x u) (raw x c) := by
  simp only [atForm,below,read,LaverWA0.MoveLive.rawPair,slot_eval _ _ u hu,slot_eval _ _ c hc]
  rfl

end Source

end LaverWA0.MoveLive
