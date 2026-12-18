import Q5Bounds.Q5.Lower.ScopedMethods
import Q5Bounds.Q5.Lower.ReserveMethod

/-!
# Reusable restriction under a declared cutoff

At the outer declaration we save a restriction world and return an
ordinary universal proof. The subject and class arrive later. The result
contains both smallness marks and the nested owner's full membership law.
-/
namespace Q5Bounds.Q5.Lower.ScopedFinite

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Within rename env)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)
open MoveLiveNest (guardAt IsSmallAt nested)
open MoveReserve (through through_mono through_gap_iff)
open ScopeSupportFibres (Position)
open private Q5Bounds.Q5.Lower.ScopedFinite.recast Q5Bounds.Q5.Lower.ScopedFinite.cutLaw
  from Q5Bounds.Q5.Lower.ScopedMethods
local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {m V d r : Nat} {a c : Raw F} {D : Desc F}
  {j : Fin (V+1)} {s t : Base m V} {x : Tuple m F} {E : Evidence m V}
  {k : Cell}

private def upper (c : Raw F) : Form (.raw::F) :=
  below (.fvar .here) (c.weakenFree Kind.raw)
private def lower (a : Raw F) : Form (.raw::F) :=
  below (a.weakenFree Kind.raw) (.fvar .here)

def nestedPacket (a c : Raw F) (D : Desc F) : Form (.raw::F) :=
  (upper c).conj ((lower a).conj (law D))
def nestedAnswer (a c : Raw F) (D : Desc F) : Form F :=
  (nestedPacket a c D).existsFreeTop Kind.raw

private def finishCode : Op :=
  .shuffle [1,0] 2 (.join (.shuffle [1,0] 2 (.join (.wrap (.call 1 [0])))))

private def packetCode : Op :=
  .mark (.mark (.alloc finishCode [0,1,2] (produceCode 3)))

private def resultKont (m : Nat) (a c : Raw F) (D : Desc F) :=
  (atForm m ((nestedAnswer a c D).weakenFree Kind.raw)).kont

private theorem finishPacket (a c : Raw F) (D : Desc F) :
    Command (fun _ _ => False) (issued D [] m V)
      [atForm m (law D),atForm m (lower a),atForm m (upper c),resultKont m a c D]
      0 finishCode := by
  intro z s E vs keep live _ _ frame
  let x : Tuple m F := fun i => z (.there i)
  let y : Obj m := z .here
  have eq : Eq (α := (space m (.raw::F)).carrier) (@z) (cons y x) := by
    funext _ i
    cases i <;> rfl
  have here : Live s y := live .here
  rw [eq] at frame
  obtain ⟨v,_,rfl,lawProof,rest⟩ := frame.uncons
  obtain ⟨l,_,rfl,lo,rest⟩ := rest.uncons
  obtain ⟨u,_,rfl,hi,rest⟩ := rest.uncons
  obtain ⟨k,_,rfl,caller,rest⟩ := rest.uncons
  cases rest
  have ret := keep.convert caller (.kont (read_lift tab (nestedAnswer a c D) (empty m) x y))
  refine Checked.shuffle (ys := [l,v]) rfl (Checked.join lo lawProof ?_)
  intro G _ added both
  refine Checked.shuffle (ys := [u,.pair l v]) rfl (Checked.join (added _ _ _ hi) both ?_)
  intro H stable old packet
  have data := stable.convert packet (read_abstract tab (nestedPacket a c D) (empty m) x y).symm
  refine Checked.wrap y here data ?_
  intro I _ wrap answer
  exact .call rfl rfl (wrap _ _ _ (old _ _ _ (added _ _ _ ret))) (.ret answer)

private theorem packet {y : Obj m}
    (wide : formulaRank D + 6 ≤ V)
    (live : (space m F).live x s) (good : Within (s.coords 0) y)
    (lo : IsSmallAt V (raw x a) y) (hi : IsSmallAt V y (raw x c))
    (methods : ∀ gs (t : Base m V), Rows tab gs s t V →
      ∀ z : Obj m, Within (t.coords 0) z →
        Methods tab (fun _ _ => False) t z (rename tab gs y)
          (payload D ((env tab m F).act gs x) z))
    (money : Reserve tab 30 s) (keep : Keeps tab E)
    (caller : E s (.kont ((atForm m (nestedAnswer a c D)).run x)) k) :
    Checked tab (fun _ _ => False) E s packetCode [k] := by
  have prep : (issued D [] m V).holds (cons y x) s := by
    refine ⟨(fun _ _ _ _ h => nomatch h),?_⟩
    intro fs t rows z inside
    let W : Tuple m (.raw::F) → Prop := fun ρ =>
      Methods tab (fun _ _ => False) t z (ρ .here) (payload (D.weakenFree Kind.raw) ρ z)
    refine Eq.mpr (congrArg W (cons_map tab fs y x)) ?_
    exact Q5Bounds.Q5.Lower.ScopedFinite.recast (methods fs t rows z inside)
      (read_lift tab D (cons z (empty m)) ((env tab m F).act fs x) (rename tab fs y)).symm
  have lawProof := provide D []
    [atForm m (lower a),atForm m (upper c),resultKont m a c D] wide
  have body := bind (S := atForm m (law D)) (R := 0) ((rankLaw D).trans wide)
    lawProof (finishPacket a c D)
  have here : Within (s.coords 0) (raw x c) := (arg m c (valueTerm_all _)).live live
  refine Checked.mark hi here ?_
  intro G _ prev upperProof
  refine Checked.mark lo good ?_
  intro H ok old lowerProof
  have up : (atForm m (upper c)).run (cons y x) = .small y (raw x c) := by
    unfold upper
    rw [read_below _ _ _ (valueTerm_all _) (valueTerm_all _),raw_lift]
    rfl
  have low : (atForm m (lower a)).run (cons y x) = .small (raw x a) y := by
    unfold lower
    rw [read_below _ _ _ (valueTerm_all _) (valueTerm_all _),raw_lift]
    rfl
  rw [← low] at lowerProof
  rw [← up] at upperProof
  have ret := keep.convert caller (.kont (read_lift tab (nestedAnswer a c D) (empty m) x y).symm)
  exact body (cons y x) s H [.fact,.fact,k] ok
    (extendLive (s := s) (x := x) (y := y) live good) money prep
    (.cons lowerProof (.cons (old _ _ _ upperProof) (.cons (old _ _ _ (prev _ _ _ ret)) .nil)))

/-- The prepared slot follows arbitrary rows by taking an image of its
own saved budget, which is strictly below the active row j. -/
def HasNest (j : Fin (V+1)) (d r : Nat) (owner : Obj m) (s : Base m V) :=
  ∃ p u, guardAt V owner = some p ∧ Entry s u j ∧ NestPlan tab d r p u

theorem HasNest.keep {owner : Obj m} {fs : List Nat}
    (h : HasNest j d r owner s) (rows : Rows tab fs s t V) :
    HasNest j d r (rename tab fs owner) t := by
  obtain ⟨p,u,hit,edge,plan⟩ := h
  have all (i : Fin (V+1)) := rows i (Nat.le_of_lt_succ i.isLt)
  have safe : (through tab fs u.budget).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono tab fs edge.edge.le)
    rw [← all j]
    exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside
  obtain ⟨v,im⟩ := MoveEntryReserve.image (A := tab) u fs safe
  refine ⟨_,v,?_,⟨?_,?_⟩,plan.keep im⟩
  · rw [MoveLiveNest.guardAt_rename,hit]; rfl
  · rw [im.budget,all]
    exact (through_gap_iff tab fs edge.edge).2 safe
  · intro i hi
    rw [all,im.row,edge.low i hi]

def nestCode : Op := .declare (.declare packetCode)

/-- The two strict drops enter the saved world and then its declaration.
Only the caller and the live assignment cross the first drop. -/
theorem HasNest.answer
    (h : HasNest j d (formulaRank D) (raw x c) s)
    (wide : formulaRank D + 6 ≤ V)
    (reach : formulaRank (nestedAnswer a c D) + 1 < j.val)
    (budget : 30 ≤ d)
    (live : (space m F).live x s) (mark : IsSmallAt V (raw x a) (raw x c))
    (keep : Keeps tab E)
    (caller : E s (.kont ((atForm m (nestedAnswer a c D)).run x)) k) :
    Checked tab (fun _ _ => False) E s nestCode [k] := by
  obtain ⟨p,u,hit,entry,plan⟩ := h
  have low : Rows tab [] s u 1 := fun i hi =>
    (entry.low i (Fin.lt_def.mpr (by omega))).symm
  have atSlot : (space m F).live x u := by
    intro i l
    have ok := (live l).move low (by cases i <;> decide)
    rwa [MoveEntryOwner.rename_nil] at ok
  have ret : E u (.kont ((atForm m (nestedAnswer a c D)).run x)) k := by
    have rank := (atForm m (nestedAnswer a c D)).height x
    have room : (Ty.kont ((atForm m (nestedAnswer a c D)).run x)).rank < j.val := by
      rw [Ty.rank,rank]
      exact reach
    have held := keep.move (fs := []) (t := u) caller (fun i hi =>
      (entry.low i (Fin.lt_def.mpr (Nat.lt_of_le_of_lt hi room))).symm)
    rwa [Ty.map_nil] at held
  refine Checked.advance entry.drop
    (plan.invokeMethods D x (by omega) hit mark (liveUpper (s := u) (σ := x) atSlot) ?_)
  intro w fs y money rows lo hi good methods
  have later := keep.move (t := w) (fs := fs) ret
    (fun i _ => rows i (Nat.le_of_lt_succ i.isLt))
  erw [Ty.map,(atForm m (nestedAnswer a c D)).act] at later
  rw [← raw_move x fs a] at lo
  rw [← raw_move x fs c] at hi
  exact packet (x := (space m F).act fs x) (y := y) wide
    ((space m F).keep (x := x) atSlot rows) good lo hi methods (money.shorten budget) keep later

def nestContext (m : Nat) (j : Fin (V+1)) (d r : Nat) (c : Raw F) :
    Context (space m F) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s := HasNest j d r (raw x c) s
  keep := by
    intro x s t fs _ held rows
    change Tuple m F at x
    rw [raw_move x fs c]
    exact held.keep rows

private def useCode : Op := .shuffle [] 0 (.shuffle [0] 2 nestCode)

private theorem usePlan (wide : formulaRank D + 6 ≤ V)
    (reach : formulaRank (nestedAnswer a c D) + 1 < j.val)
    (budget : 30 ≤ d) :
    Build (fun _ _ => False) (nestContext m j d (formulaRank D) c)
      (stack m [below a c]) (atForm m (nestedAnswer a c D)) 0 useCode := by
  intro x s E vs keep live _ held frame
  obtain ⟨k,_,rfl,caller,rest⟩ := frame.uncons
  obtain ⟨v,_,rfl,small,rest⟩ := rest.uncons
  cases rest
  change Tuple m F at x
  change HasNest j d (formulaRank D) (raw x c) s at held
  change E s ((atForm m (below a c)).run x) v at small
  erw [read_below x a c (valueTerm_all _) (valueTerm_all _)] at small
  refine Checked.reveal (j := 1) rfl small ?_
  intro mark
  exact Checked.shuffle (ys := [k]) rfl
    (held.answer (x := x) wide reach budget live mark keep caller)

private def abstractCode (code : Op) := Op.alloc (.shuffle [0] 2 code) [0] (.call 1 [0])

private theorem abstractRank {i : Kind} (p : Form (i::F)) :
    formulaRank p.abstractFreeTop = formulaRank p :=
  formulaRank_subst p .abstractFreeTop

private theorem allNest {i : Kind} {p : Form (i::F)} {L : Nat} {code : Op}
    (wide : formulaRank p + 2 ≤ V)
    (body : Build (fun _ _ => False) (nestContext m j d r (c.weakenFree i))
      [] (atForm m p) L code) :
    Build (fun _ _ => False) (nestContext m j d r c) []
      (atForm m (p.forallFreeTop i)) (cutCost 0 L) (abstractCode code) := by
  apply allI (L := L) (d := code) (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := []) (C := nestContext m j d r c)
  · rwa [abstractRank]
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money held frame
  obtain ⟨k,_,rfl,caller,rest⟩ := frame.uncons
  cases rest
  change Tuple m F at x
  have slot : HasNest j d r (raw (cons y x) (c.weakenFree i)) s := by
    rw [raw_lift x y c]
    exact held
  exact body (cons y x) s E [k] keep
    (extendLive (s := s) (x := x) live good) money slot
    (.cons (keep.convert caller (.kont (read_abstract tab p (empty m) x y))) .nil)

private abbrev xArg (F : Ctx) : Raw (.cls::.raw::F) := .fvar (.there .here)
private abbrev oldCut (c : Raw F) : Raw (.cls::.raw::F) :=
  (c.weakenFree Kind.raw).weakenFree Kind.cls

/-- A nested descriptor may depend on every old parameter, as well as
the raw subject and an arbitrary class arriving at a later call. -/
def restriction (c : Raw F) (D : Desc (.cls::.raw::F)) : Form F :=
  (((below (xArg F) (oldCut c)).imp
    (nestedAnswer (xArg F) (oldCut c) D)).forallFreeTop Kind.cls).forallFreeTop Kind.raw

def restrictionCode : Op := abstractCode (abstractCode (lambda 0 useCode))

theorem restrictedRank (a c : Raw F) (D : Desc F) :
    formulaRank (nestedAnswer a c D) ≤ formulaRank D + 5 := by
  have h := rankLaw D
  unfold nestedAnswer Formula.existsFreeTop
  rw [formulaRank,abstractRank]
  simp only [nestedPacket,upper,lower,below,formulaRank,sortRank]
  omega

theorem restrictionRank (c : Raw F) (D : Desc (.cls::.raw::F)) :
    formulaRank (restriction c D) ≤ formulaRank D + 11 := by
  have h := restrictedRank (xArg F) (oldCut c) D
  simp only [restriction,Formula.forallFreeTop,formulaRank,abstractRank,below]
  omega

theorem restrictionProof (c : Raw F) (D : Desc (.cls::.raw::F))
    (wide : formulaRank D + 11 ≤ V)
    (reach : formulaRank D + 6 < j.val) (budget : 30 ≤ d) :
    Build (fun _ _ => False) (nestContext m j d (formulaRank D) c) []
      (atForm m (restriction c D)) 9 restrictionCode := by
  have rank := restrictedRank (xArg F) (oldCut c) D
  unfold restriction
  apply allNest (L := 6) (code := abstractCode (lambda 0 useCode))
  · simp only [Formula.forallFreeTop,formulaRank,abstractRank,below]
    omega
  apply allNest (L := 3) (code := lambda 0 useCode)
  · simp only [formulaRank,below]
    omega
  apply arrowContext (Γ := []) (L := 0)
  · simp only [formulaRank,below]
    omega
  exact usePlan (c := oldCut c) (by omega) (by omega) budget

/-- Both the outer law and the saved restriction slot are valid in the
same running branch. Only restriction uses the latter certificate. -/
private def prepared (m : Nat) (D : Desc F) (K : Book (.raw::F))
    (j : Fin (V+1)) (d r : Nat) : Context (space m (.raw::F)) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s := (issued D K m V).holds x s ∧ HasNest j d r (x .here) s
  keep := by
    intro x s t fs live h rows
    exact ⟨(issued D K m V).keep live h.1 rows, h.2.keep rows⟩

def bindNested (n : Nat) (code : Op) :=
  Op.alloc (.shuffle [1,0] 2 code) (List.range (n+1)) (.shuffle [0] (n+2) restrictionCode)

private theorem prepCut
    {K : Book (.raw::F)} {Γ : Assumptions (.raw::F)} {q : Form (.raw::F)}
    {L : Nat} {code : Op} (P : Desc (.cls::.raw::.raw::F))
    (wide : formulaRank P + 12 ≤ V) (reach : formulaRank P + 6 < j.val) (budget : 30 ≤ d)
    (child : Build (fun _ _ => False) (issued D K m V)
      (stack m (restriction (.fvar .here) P :: Γ)) (atForm m q) L code) :
    Build (fun _ _ => False) (prepared m D K j d (formulaRank P))
      (stack m Γ) (atForm m q) (cutCost 9 L) (bindNested Γ.length code) := by
  let T := atForm m (restriction (.fvar .here) P)
  have ok : T.rank+1 ≤ V := by
    change formulaRank (restriction (.fvar .here) P) + 1 ≤ V
    have := restrictionRank (.fvar .here) P
    omega
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine bind (S := T) (Γ := (atForm m q).kont :: stack m Γ) ok ?_ ?_
  · intro x s E vs keep live money book frame
    have size : (stack m Γ).length + 2 = vs.length := by simpa [types] using frame.length
    obtain ⟨k,rest,rfl,caller,_⟩ := frame.uncons
    refine Checked.shuffle (ys := [k]) rfl ?_
    rw [size,List.drop_length,List.append_nil]
    exact restrictionProof (.fvar .here) P (by omega) reach budget
      x s E [k] keep live money book.2 (.cons caller .nil)
  · intro x s E vs keep live money book frame
    obtain ⟨v,_,rfl,token,rest⟩ := frame.uncons
    obtain ⟨k,tail,rfl,caller,old⟩ := rest.uncons
    exact Checked.shuffle (ys := [k,v]) rfl
      (child x s E (k::v::tail) keep live money book.1 (.cons caller (.cons token old)))

def nestLawCode (n : Nat) (code : Op) : Op :=
  .declare (bindNested n (cutLawCode (n+1) code))

def nestGrade (L : Nat) := cutCost 9 (cutCost 27 L) + 11

/-- An outer declaration with a reusable nested-declaration procedure.
The child has ordinary hypotheses for both laws. The extra class
parameter of P is supplied at use time and may be declared later. -/
theorem outerWithNest {K : Book F} {Γ : Assumptions F} {q : Form F} {L R : Nat} {code : Op}
    (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) (P : Desc (.cls::.raw::.raw::F))
    (bound : R+6 ≤ V) (le : formulaRank D ≤ R) (all : ∀ b ∈ rs, formulaRank b ≤ R)
    (room : formulaRank P + 6 ≤ R)
    (body : Scoped (.outer (.fvar .here) :: declare K a D rs)
      (law D :: restriction (.fvar .here) P :: liftHyps .raw Γ)
      (q.weakenFree Kind.raw) m V L code) :
    Scoped K Γ q m V (nestGrade L) (nestLawCode Γ.length code) := by
  have width : R+2 ≤ V := by omega
  let i : Fin (V+1) := ⟨R+2,by omega⟩
  have enough : formulaRank P + 6 < i.val := by change _ < R+2; omega
  have size : 30 ≤ cutCost 9 (cutCost 27 L) := by unfold cutCost; omega
  have use := prepCut P (by omega) enough size
    (Q5Bounds.Q5.Lower.ScopedFinite.cutLaw D (by omega) body)
  rw [List.length_cons,show (liftHyps Kind.raw Γ).length = Γ.length from List.length_map _] at use
  intro x s E vs keep live money book frame
  have ha := valueTerm_all a
  have here : Within (s.coords 0) (raw x a) := (arg m a ha).live live
  have caps : ∀ {i} (l : Variable F i), Within (s.coords (high V)) (x l) := liveUpper (σ := x) (s := s) live
  unfold nestGrade at money
  obtain ⟨t,u,f,fs,run,drop,rows,key,fit,edge,_,plan,_,agree⟩ :=
    money.install (r := formulaRank P) width (by omega)
  have owner := MoveLiveNest.nested_live (D := D) (σ := x) (fit 0) fit caps
  have same := agree (env tab m F) x caps
  let σ : Tuple m F := (space m F).act [f] x
  let y := nested (s.coords 0) s.coords D x
  have eq : Eq (α := (space m F).carrier) ((space m F).act fs x) σ := same
  have there : (space m F).live σ t := by
    rw [← eq]
    exact (space m F).keep (x := x) live rows
  have current : BookAt K σ t := by
    rw [← eq]
    exact (declarations.context K m V).keep live book rows
  have small : Within (s.coords 0) (raw σ a) := by
    unfold σ
    rw [raw_move x [f] a,here.fix (A := tab) f key.crit.ge]
    exact here
  have ok := issueBook (K := K) (x := x) (s := t) ha key owner current there small rs le all
  have moved := frame.keep keep rows
  have actual : Eq (α := (space m F).carrier) (@Space.act tab m (space m F) fs x) (@σ) := same
  rw [types_act,actual] at moved
  obtain ⟨k,rest,rfl,caller,old⟩ := moved.uncons
  refine Checked.advance drop ?_
  refine use (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) run
    ⟨⟨ok,?_⟩,⟨_,u,MoveLiveNest.guardAt_nested,edge,plan⟩⟩
    (.cons (keep.convert caller (.kont (read_lift tab q (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))
  intro gs w later z good
  change Tuple m F at x
  have shifted : Within (w.coords 0) (rename tab gs y) :=
    later.live (X := MoveEntryOwner.obj tab m) (x := y) owner
  unfold y at shifted
  rw [MoveLiveNest.rename_nested] at shifted
  have h := methods (fun _ _ => False) (by omega) ((key.keep later).handle le) shifted good
  let W : Tuple m (.raw::F) → Prop := fun ρ =>
    Methods tab (fun _ _ => False) w z (ρ .here) (payload (D.weakenFree Kind.raw) ρ z)
  refine Eq.mpr (congrArg W (cons_map tab gs y σ)) ?_
  change Methods tab (fun _ _ => False) w z (rename tab gs y)
    (payload (D.weakenFree Kind.raw)
      (cons (rename tab gs y) ((env tab m F).act gs ((env tab m F).act [f] x))) z)
  unfold y
  rw [MoveLiveNest.rename_nested,← MoveLiveNest.env_rebase tab gs f x]
  exact Q5Bounds.Q5.Lower.ScopedFinite.recast h (read_lift tab D (cons z (empty m)) _ _).symm

/-- This rank includes the outer decoder, every recorded relation, and
the rank of the caller passed to the saved restriction procedure. -/
def nestRank (D : Desc F) (rs : List (BinaryDesc F)) (P : Desc (.cls::.raw::.raw::F)) :=
  max (formulaRank P + 6) (max (formulaRank D) ((rs.map formulaRank).sum))

def nestCost (D : Desc F) (rs : List (BinaryDesc F)) (P : Desc (.cls::.raw::.raw::F)) (L : Nat) :=
  max (nestRank D rs P + 6) (nestGrade L)

/-- The induction step in the same order of quantifiers as the finite
compiler. The generated code and its cost are chosen before m and V. -/
theorem compileNested {K : Book F} {Γ : Assumptions F} {q : Form F}
    (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) (P : Desc (.cls::.raw::.raw::F))
    (L : Nat)
    (child : ∃ op, ∀ m V d, L ≤ V → L ≤ d →
      Scoped (.outer (.fvar .here) :: declare K a D rs)
        (law D :: restriction (.fvar .here) P :: liftHyps .raw Γ)
        (q.weakenFree Kind.raw) m V d op) :
    ∃ op, ∀ m V d, nestCost D rs P L ≤ V → nestCost D rs P L ≤ d →
      Scoped K Γ q m V d op := by
  obtain ⟨op,body⟩ := child
  refine ⟨nestLawCode Γ.length op,?_⟩
  intro m V d wide fuel
  have sub : L ≤ V := by unfold nestCost nestGrade cutCost at wide; omega
  have registered : ∀ b ∈ rs, formulaRank b ≤ nestRank D rs P := by
    intro b h
    apply le_trans _ ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
    have incl : formulaRank b ∈ rs.map formulaRank := List.mem_map_of_mem h
    suffices ∀ xs : List Nat, formulaRank b ∈ xs → formulaRank b ≤ xs.sum from this _ incl
    intro xs
    induction xs with
    | nil => simp
    | cons w ws ih =>
      rw [List.sum_cons]
      rintro hit
      rcases List.mem_cons.mp hit with e | e
      · omega
      · exact (ih e).trans (Nat.le_add_left ..)
  have h := outerWithNest (R := nestRank D rs P) a D rs P
    ((Nat.le_max_left ..).trans wide) ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
    registered (Nat.le_max_left ..) (body m V L sub le_rfl)
  intro x s E vs keep live money
  exact h x s E vs keep live (money.shorten ((Nat.le_max_right ..).trans fuel))

/-- The descriptor for ordinary restriction. The first conjunct is
literal membership in the argument. The second is the class chosen
at the later call. -/
def subsetDescriptor (F : Ctx) : Desc (.cls::.raw::F) :=
  .conj (.rel .member (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil)))
    (.rel .belongs (.cons (.bvar .here) (.cons (.fvar .here) .nil)))

theorem subsetDescriptor_rank (F : Ctx) : formulaRank (subsetDescriptor F) = 1 := rfl

end Q5Bounds.Q5.Lower.ScopedFinite
