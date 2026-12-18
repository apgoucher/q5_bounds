import Q5Bounds.Q5.Lower.ReserveClauses
import Q5Bounds.Compiler.Comprehension

/-!
# Class comprehension in a finite grid

The owner, unpacking body and payload conversions are those of
Compiler/Comprehension.lean. We save the two methods with independent
reserves. Packing spends three points saved with the method. The subject
is chosen after the class has been formed, with no smallness premise.
-/

open private LaverWA0.MoveLive.Source.ClassPoint.ownerUnder
  LaverWA0.MoveLive.Source.ClassPoint.openBody
  LaverWA0.MoveLive.Source.ClassPoint.fieldFixed
  LaverWA0.MoveLive.Source.ClassPoint.methodsCode
  LaverWA0.MoveLive.Source.ClassPoint.offer from Q5Bounds.Compiler.Comprehension

namespace Q5Bounds.Q5.Lower.ClassReserve

open LaverWA0 MoveLive MoveLive.Source MoveLive.Source.ClassPoint
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (signature fixes_below_signature)
open MoveEntryOwner (Value Tuple Obj Within env rename)
open MoveEntryReserve (idle)
open MoveEntryDecoder (VectorAt moved)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {m V : Nat} {s t : Base m V} {q : VectorAt m V}
  {D : Desc F} {σ : Tuple m F} {a : Nat} {x : Obj m}

private theorem closeBody (reserve : Reserve tab 3 s) (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) (live : Within (s.coords 0) x) :
    Implements tab (fun _ _ => False) s
      (.arr (payload D σ x) (.bel x (classKey q D σ))) idle issueCode [] := by
  intro fs w image _ G keep _ args inputs
  have handle := key.keep (fs := fs) (t := w) (fun j _ => image.row j)
  have here : Within (w.coords (high V)) (classKey (moved tab fs q) D ((env tab m F).act fs σ)) := fun {_} j =>
    LaverWA0.MoveLive.Source.ClassPoint.ownerUnder (fs := fs) (t := w) (σ := σ) (D := D) (@owner) (fun l _ => image.row l) j
  have subject := atImage live image
  simp only [Ty.map,payload_map,classKey_map] at inputs
  cases inputs with
  | imp field caller =>
    obtain ⟨t,u,f,push,_,_⟩ := (reserve.keep image).save (L := 0) (R := 0) (high V)
    refine Checked.packClass rfl field handle (@here) subject push ?_
    intro H _ old token
    have k := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    simp only [Ty.map,subject.fix (A := tab) f (lower push),
      here.fix (A := tab) f push.critical.ge] at k
    exact Checked.call rfl rfl (old _ _ _ k) (.ret token)

/-- In the first saved frame the subject is already known and the
field is a future argument. The second saved frame will receive a
receipt from an arbitrary subsequent computation. -/
private theorem produceMethods (reserve : Reserve tab 6 s) (wide : formulaRank D + 3 ≤ V)
    (key : ClassHandle tab q (formulaRank D) s a)
    (owner : Within (s.coords (high V)) (classKey q D σ)) (live : Within (s.coords 0) x) :
    Produces tab (fun _ _ => False) s
      (.pair (.arr (.bel x (classKey q D σ)) (payload D σ x))
        (.arr (payload D σ x) (.bel x (classKey q D σ)))) idle LaverWA0.MoveLive.Source.ClassPoint.methodsCode := by
  intro E k keep _ caller
  let back := Ty.arr (payload D σ x) (.bel x (classKey q D σ))
  let fore := Ty.arr (.bel x (classKey q D σ)) (payload D σ x)
  have first : (high V).val < back.rank ∧ back.rank ≤ V := by
    simp only [back,Ty.rank,payload_rank D σ x,high]
    omega
  have second : (high V).val < fore.rank ∧ fore.rank ≤ V := by
    simp only [fore,Ty.rank,payload_rank D σ x,high]
    omega
  let i : Fin (V+1) := ⟨back.rank,Nat.lt_succ_of_le first.2⟩
  let j : Fin (V+1) := ⟨fore.rank,Nat.lt_succ_of_le second.2⟩
  obtain ⟨t,u,f,push,run,held⟩ := reserve.save (L := 3) (R := 3) i
  have hi : high V < i := Fin.lt_def.mpr first.1
  have upper : (s.coords (high V)).val ≤ signature m f := by
    rw [push.critical]
    exact s.ordered.monotone hi.le
  have k' := keep.move (t := t) (fs := [f]) caller (fun l _ => push.leftRows l)
  simp only [Ty.map,
    LaverWA0.MoveLive.Source.ClassPoint.fieldFixed (σ := σ) (D := D) (@owner) live f upper,live.fix (A := tab) f (lower push),
    owner.fix (A := tab) f upper] at k'
  have stored := key.keep (t := u) (fs := []) (fun l _ => push.rightRows l)
  have ownU : Within (u.coords (high V)) (classKey q D σ) := by
    rw [push.rightRows]; exact owner
  have liveU : Within (u.coords 0) x := by rw [push.rightRows]; exact live
  refine allocate (T := back) (caps := []) keep push rfl trivial rfl (fun _ h => nomatch h)
    (closeBody (D := D) (σ := σ) held stored ownU liveU) ?_
  intro G stable old pack
  have handle := key.keep (t := t) (fs := [f]) (fun l _ => push.leftRows l)
  have eq : moved tab [f] q = q := funext fun l =>
    Fin.ext (fixes_below_signature tab m f _
      (Nat.lt_of_lt_of_le (((classKey_live (D := D) (σ := σ) (q := q)).mp (@owner)).1 l) upper))
  rw [eq] at handle
  have ownT : Within (t.coords (high V)) (classKey q D σ) := by
    rw [push.low _ hi,push.rightRows]; exact owner
  have liveT := after push live
  obtain ⟨w,v,g,next,_,_⟩ := run.save (L := 0) (R := 0) j
  have upper' : (t.coords (high V)).val ≤ signature m g := by
    rw [next.critical]
    exact t.ordered.monotone (Fin.le_def.mpr second.1.le)
  have stored' := handle.keep (t := v) (fs := []) (fun l _ => next.rightRows l)
  have ownV : Within (v.coords (high V)) (classKey q D σ) := by
    rw [next.rightRows]; exact ownT
  refine allocate (T := fore) (caps := []) stable next rfl trivial rfl (fun _ h => nomatch h)
    (LaverWA0.MoveLive.Source.ClassPoint.openBody (D := D) (σ := σ) x stored' ownV) ?_
  intro H _ retained unpack
  have k'' := stable.move (t := w) (fs := [g]) (old _ _ _ k') (fun l _ => next.leftRows l)
  have pack' := stable.move (t := w) (fs := [g]) pack (fun l _ => next.leftRows l)
  simp only [back,Ty.map,
    LaverWA0.MoveLive.Source.ClassPoint.fieldFixed (σ := σ) (D := D) (@ownT) liveT g upper',liveT.fix (A := tab) g (lower next),
    ownT.fix (A := tab) g upper'] at k'' pack'
  refine Checked.join unpack (retained _ _ _ pack') ?_
  intro J _ last pair
  exact Checked.call rfl rfl (last _ _ _ (retained _ _ _ k'')) (.ret pair)

private def Ready (D : Form (.raw::F)) (σ : Tuple m F) (C : Value m .cls) (s : Base m V) : Prop :=
  ∀ fs (w : Base m V), Rows tab fs s w V → ∀ x : Obj m, Within (w.coords 0) x →
    Reserve tab 6 w → Produces tab (fun _ _ => False) w
      (methods D ((space m F).act fs σ) (rename tab fs C) x) idle LaverWA0.MoveLive.Source.ClassPoint.methodsCode

private theorem serve {D : Form (.raw::F)} {σ : Tuple m F} {C : Value m .cls}
    (ready : Ready D σ C s) {u : Base m V} (rows : ∀ i, u.coords i = s.coords i)
    (reserve : Reserve tab 6 u) :
    Implements tab (fun _ _ => False) u (.all .raw (point D) (cons C (empty m)) σ) idle
      LaverWA0.MoveLive.Source.ClassPoint.methodsCode [] := by
  intro fs w image paid G keep _ args given
  simp only [Ty.map] at given
  obtain ⟨x,k,rfl,live,caller⟩ := given.universal
  have vacant : Eq (α := Tuple m []) ((env tab m []).act fs (empty m)) (empty m) := by
    funext i j; cases j
  have eq := cons_map tab fs C (empty m)
  rw [vacant] at eq
  rw [eq] at caller
  have step : Rows tab fs s w V := by
    intro i _
    rw [image.row,rows]
  exact ready fs w step x live (reserve.keep image) G k keep paid
    (keep.convert caller (.kont (pointAt D _ _ x)))

private theorem packageAt {D : Form (.raw::F)} {σ : Tuple m F} {C : Value m .cls}
    (reserve : Reserve tab 9 s) (wide : formulaRank (point D) + 2 ≤ V) (live : (space m F).live σ s)
    (here : Live s C) (ready : Ready D σ C s) :
    Produces tab (fun _ _ => False) s (read (instanceOf D) (empty m) σ)
      idle (LaverWA0.MoveLive.Source.ClassPoint.offer LaverWA0.MoveLive.Source.ClassPoint.methodsCode) := by
  intro E k keep _ caller
  let j : Fin (V+1) := ⟨_,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,a,push,_,held⟩ := reserve.save (L := 0) (R := 6) j
  refine allocate (T := .all .raw (point D) (cons C (empty m)) σ) (caps := [])
    keep push rfl trivial rfl (fun _ h => nomatch h) (serve ready push.rightRows held) ?_
  intro G stable old law
  have moved := stable.move (t := t) (fs := [a]) (old _ _ _ caller)
    (fun i _ => push.leftRows i)
  have upper : (s.coords (high V)).val ≤ Q5Bounds.FiniteTable.signature m a := by
    rw [push.critical]
    exact s.ordered.monotone (show high V ≤ j from
      Fin.le_def.mpr (by change min 1 V ≤ formulaRank (point D) + 2; omega))
  have fixed := (space m F).fix live a upper
  have vacant : Eq (α := Tuple m []) ((env tab m []).act [a] (empty m)) (empty m) := by
    funext i l; cases l
  change G t (.kont (.someValue .cls (.forallE .raw (point D))
    ((env tab m []).act [a] (empty m)) ((space m F).act [a] σ))) k at moved
  rw [fixed,vacant] at moved
  have later := Live.keep here (show Rows tab [a] s t V from fun i _ => push.leftRows i)
  rw [Live.fix (A := tab) here a upper] at later
  refine Checked.wrap (p := .forallE .raw (point D)) (β := empty m) (σ := σ) C later law ?_
  intro H _ retained value
  exact Checked.call rfl rfl (retained _ _ _ moved) (.ret value)

private theorem fresh (reserve : Reserve tab 17 s) (P : Form (.raw::F))
    (wide : formulaRank P.abstractFreeTop + 3 ≤ V) (σ : Tuple m F) (live : (space m F).live σ s) :
    ∃ (fs : List Nat) (t : Base m V) (C : Value m .cls),
      t.budget < s.budget ∧ Rows tab fs s t V ∧ Live t C ∧
      Reserve tab 9 t ∧ Ready P ((space m F).act fs σ) C t := by
  let B : Desc F := P.abstractFreeTop
  change formulaRank B + 3 ≤ V at wide
  have caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j) := by
    intro i j
    exact Live.upper (s := s) (x := σ j) (live j)
  obtain ⟨w,a,drop,money,key,owner,_,fs,rows,fixed⟩ :=
    reserve.classBirth (d := 9) B σ (by omega) caps
  refine ⟨fs,w,classKey s.coords B σ,drop,rows,owner,money,?_⟩
  have eq : Eq (α := Tuple m F) ((space m F).act fs σ) σ := by
    funext i j
    exact fixed _ (caps j)
  rw [eq]
  intro gs t step x lx money'
  have handle := key.keep (t := t) (fs := gs) (fun i _ => step i (Nat.le_of_lt_succ i.isLt))
  have here : Within (t.coords (high V)) (classKey (moved tab gs s.coords) B ((env tab m F).act gs σ)) :=
    fun {_} j => LaverWA0.MoveLive.Source.ClassPoint.ownerUnder (σ := σ) (D := B) (@owner) step j
  rw [classKey_map]
  have changeField := read_abstract tab P (empty m) ((space m F).act gs σ) x
  exact (produceMethods (D := B) money' wide handle (@here) lx).convert
    (.pair (.arr .same changeField) (.arr changeField .same))

/-- The run-time code is independent of the formula. The captured
descriptor determines its types. -/
def program (n : Nat) := Op.shuffle [0] (n+1) (.declare
  (LaverWA0.MoveLive.Source.ClassPoint.offer LaverWA0.MoveLive.Source.ClassPoint.methodsCode))

def width (P : Form (.raw::F)) :=
  max (formulaRank P.abstractFreeTop + 3) (formulaRank (point P)+2)

/-- The open instance works with any extra scope records and hypotheses.
Formation uses eight points, the binder three, the methods six. -/
theorem instanceOpen {K : Book F} {Γ : Assumptions F}
    (P : Form (.raw::F)) (wide : width P ≤ V) :
    Scoped K Γ (instanceOf P) m V 17 (program Γ.length) := by
  intro σ s E xs keep live paid _ frame
  have size : Γ.length + 1 = xs.length := by simpa [types,stack] using frame.length
  obtain ⟨k,vs,rfl,caller,_⟩ := frame.uncons
  refine Checked.shuffle (ys := [k]) rfl ?_
  rw [size,List.drop_length,List.append_nil]
  unfold width at wide
  obtain ⟨fs,t,C,drop,rows,here,money,ready⟩ := fresh paid P (by omega) σ live
  apply Checked.advance drop
  have moved := keep.move (t := t) (fs := fs) caller
    (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
  have eq := (atForm m (instanceOf P)).act fs σ
  change E t (.kont (((atForm m (instanceOf P)).run σ).map tab fs)) k at moved
  rw [eq] at moved
  exact packageAt money (by omega) ((space m F).keep live rows) here ready E k keep (idlePaid tab t) moved

def introduce (n : Nat) (d : Op) :=
  Op.alloc (.shuffle [0] 2 d) (List.range (n+1)) (.call 1 [0])

/-- Binding one parameter saves the child reserve. This rule accepts
a class argument, a raw argument, or a number on equal terms. -/
theorem forallIn {K : Book F} {Γ : Assumptions F} {i : Kind}
    {p : Form (i::F)} {L : Nat} {d : Op} (wide : formulaRank p.abstractFreeTop + 2 ≤ V)
    (body : Scoped (liftBook i K) (liftHyps i Γ) p m V L d) :
    Scoped K Γ (p.forallFreeTop i) m V (L+3) (introduce Γ.length d) := by
  let T := atForm m (p.forallFreeTop i)
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  have cost : L+3 = cutCost 0 L := by unfold cutCost; omega
  rw [cost]
  refine saveBody (S := T) (Γ := T.kont :: stack m Γ) wide (fun _ => trivial) ?_ ?_
  · intro x s E vs keep live paid book frame args inputs
    obtain ⟨_,rest,rfl,_,old⟩ := frame.uncons
    change Supply E s (.all i p.abstractFreeTop (empty m) x) args at inputs
    obtain ⟨y,k,rfl,good,caller⟩ := inputs.universal
    have lifted := (declarations_lift (K := K) (x := x) (s := s) y live good book).1
    refine Checked.shuffle (ys := [k]) rfl ?_
    exact body (cons y x) s E (k::rest) keep
      (extendLive (s := s) (x := x) live good) paid lifted
      (.cons (keep.convert caller (.kont (read_abstract tab p (empty m) x y)))
        (liftFrame (Γ := Γ) keep x y old))
  · intro x s E vs _ _ _ _ frame
    obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
    obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
    exact Checked.call rfl rfl caller (.ret proof)

/-- Universally close all free parameters. Each new binder incurs one
allocation regardless of the kind or eventual argument. -/
def wrapAll : Nat → Op → Op
  | 0, code => code
  | n+1, code => wrapAll n (introduce 0 code)

theorem close {L : Nat} {code : Op} (p : Form F)
    (wide : formulaRank p + 2 * F.length ≤ V)
    (body : Scoped [] [] p m V L code) :
    Scoped [] [] (Metatheory.Formula.forall_close p) m V (L + 3 * F.length)
      (wrapAll F.length code) := by
  induction F generalizing L code with
  | nil => simpa [wrapAll,Metatheory.Formula.forall_close] using body
  | cons i G ih =>
    rw [List.length_cons] at wide ⊢
    have rank : formulaRank p.abstractFreeTop = formulaRank p := formulaRank_subst p _
    have step := forallIn (K := []) (Γ := []) (p := p) (m := m)
      (L := L) (d := code) (V := V) (by omega) body
    have cap : formulaRank (p.forallFreeTop i) + 2 * G.length ≤ V := by
      change formulaRank p.abstractFreeTop + 2 + 2 * G.length ≤ V
      omega
    rw [show L + 3 * (G.length + 1) = L + 3 + 3 * G.length by omega]
    exact ih (p.forallFreeTop i) cap step

theorem size (P : Form (.raw::F)) : width P = max (formulaRank P) 1 + 4 := by
  simp only [width,Formula.abstractFreeTop,point,formulaRank,formulaRank_subst,atom]
  omega

theorem rankClosed (p : Form F) :
    formulaRank (Metatheory.Formula.forall_close p) = formulaRank p + 2 * F.length := by
  induction F with
  | nil => simp [Metatheory.Formula.forall_close]
  | cons i G ih =>
    rw [Metatheory.Formula.forall_close, ih (p.forallFreeTop i)]
    simp only [Formula.forallFreeTop, Formula.abstractFreeTop,formulaRank,formulaRank_subst,List.length_cons]
    omega

theorem rankComprehension (P : Form (.raw::F)) :
    formulaRank (comprehension P) = max (formulaRank P) 1 + 4 + 2 * F.length := by
  change formulaRank (Metatheory.Formula.forall_close (instanceOf P)) = _
  rw [rankClosed]
  simp only [instanceOf,point,atom,formulaRank,formulaRank_subst,sortRank]
  omega

/-- Full class comprehension at a fixed cap, including the universal
closure of the descriptor's numerical, raw and class parameters. -/
theorem comprehensionScoped (P : Form (.raw::F))
    (wide : formulaRank (comprehension P) ≤ V) :
    Scoped [] [] (comprehension P) m V (17 + 3 * F.length) (wrapAll F.length (program 0)) := by
  rw [rankComprehension] at wide
  refine close (instanceOf P) ?_ (instanceOpen P (by rw [size]; omega))
  rw [← rankClosed]
  exact (rankComprehension P).le.trans wide

end Q5Bounds.Q5.Lower.ClassReserve
