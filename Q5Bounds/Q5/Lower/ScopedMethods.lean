import Q5Bounds.Q5.Lower.ReserveHilbert
import Q5Bounds.Q5.Lower.ReserveLaws

/-! Package the declaration's three finite methods as a single ordinary
universal hypothesis. Both the member and the future caller are formal. -/

namespace Q5Bounds.Q5.Lower.ScopedFinite

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveEntryOwner (Tuple Obj Within rename env)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (idle)
local notation "tab" => Q5Bounds.tables

variable {F : Ctx}
def pointM (F : Ctx) : Desc (.raw::F) :=
  .rel .member (.cons (.bvar .here) (.cons (.fvar .here) .nil))
def pointG (F : Ctx) : Desc (.raw::F) :=
  .rel .below (.cons (.bvar .here) (.cons (.fvar .here) .nil))
def point (D : Desc F) : Desc (.raw::F) :=
  (pointM F).iff ((pointG F).conj (D.weakenFree Kind.raw))
def law (D : Desc F) : Form (.raw::F) := .forallE .raw (point D)

section
variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop}
    {Γ : List (Family X)} {S T M G D : Family X} {L : Nat} {l r p code : Op}

private theorem impI (wide : (S.arr T).rank ≤ V)
    (child : Build Q C (S :: Γ) T L code) :
    Build Q C Γ (S.arr T) (cutCost 0 L) (lambda Γ.length code) := by
  refine saveBody (S := S.arr T) (Γ := (S.arr T).kont :: Γ) wide (fun _ => trivial) ?_ ?_
  · intro x s E xs keep live paid ctx frame args input
    obtain ⟨_,vs,rfl,_,rest⟩ := Frame.uncons frame
    change Supply E s (.arr (S.run x) (T.run x)) args at input
    cases input with
    | @imp _ _ v k ref caller =>
      exact Checked.shuffle (ys := [k,v]) rfl
        (child x s E (k::v::vs) keep live paid ctx (.cons caller (.cons ref rest)))
  · intro x s E xs _ _ _ _ frame
    obtain ⟨_,_,rfl,fn,tail⟩ := Frame.uncons frame
    obtain ⟨_,_,rfl,caller,_⟩ := Frame.uncons tail
    exact Checked.call rfl rfl caller (.ret fn)

private theorem buildOfProduces
    (producer : ∀ (x : X.carrier) (s : Base m V), X.live x s →
      C.holds x s → Reserve A L s → Produces A Q s (S.run x) idle p) :
    Build Q C Γ S L (.shuffle [0] (Γ.length+1) p) := by
  intro x s E xs keep live paid book frame
  have size : Γ.length + 1 = xs.length := by simpa [types] using frame.length
  obtain ⟨k,vs,rfl,caller,_⟩ := frame.uncons
  refine Checked.shuffle (ys := [k]) rfl ?_
  rw [size,List.drop_length,List.append_nil]
  exact producer x s live book paid E k keep (idlePaid _ _) caller

private theorem guardedIff (mr : M.rank = 0) (gr : G.rank = 0) (wide : D.rank + 6 ≤ V)
    (guard : Build Q C Γ (M.arr G) 3 l)
    (openField : Build Q C Γ (M.arr D) 3 r)
    (issue : Build Q C Γ (G.arr (D.arr M)) 9 p) :
    Build Q C Γ ((M.arr (G.pair D)).pair ((G.pair D).arr M))
      24 (guardedCode Γ.length l r p) := by
  have member : Build Q C (M :: Γ) M 0 (.call 0 [1]) := useAt (n := 0) rfl
  have pair : Build Q C (G.pair D :: Γ) (G.pair D) 0 (.call 0 [1]) := useAt (n := 0) rfl
  have projection : (G.pair D).rank + 1 ≤ V := by simp only [Family.pair]; omega
  have mark := impE (by simp only [Family.arr]; omega) (guard.weaken M) member
  have field := impE (by simp only [Family.arr]; omega) (openField.weaken M) member
  have forward := impI (by simp only [Family.arr,Family.pair]; omega) (andI projection mark field)
  have applied := impE (by simp only [Family.arr]; omega)
    (issue.weaken (G.pair D)) (andL projection pair)
  have back := impE (by simp only [Family.arr]; omega) applied (andR projection pair)
  have reverse := impI (by simp only [Family.arr,Family.pair]; omega) back
  exact andI (by simp only [Family.arr,Family.pair]; omega) forward reverse

private theorem buildLaws (mr : M.rank = 0) (gr : G.rank = 0) (wide : D.rank + 6 ≤ V)
    (available : ∀ (x : X.carrier) (s : Base m V), X.live x s →
      C.holds x s → ∃ u c, M.run x = .mem u c ∧ G.run x = .small u c ∧ Methods A Q s u c (D.run x)) :
    Build Q C Γ ((M.arr (G.pair D)).pair ((G.pair D).arr M)) 24 (lawCode Γ.length) := by
  refine guardedIff
    (l := .shuffle [0] (Γ.length+1) (give project))
    (r := .shuffle [0] (Γ.length+1) (give (.unpack 0 1)))
    (p := .shuffle [0] (Γ.length+1) (give saveGuard))
    mr gr wide (buildOfProduces ?_) (buildOfProduces ?_) (buildOfProduces ?_)
  · intro x s live ctx
    obtain ⟨u,c,em,eg,law⟩ := available x s live ctx
    simpa only [Family.arr,em,eg] using law.1
  · intro x s live ctx
    obtain ⟨u,c,em,_,law⟩ := available x s live ctx
    simpa only [Family.arr,em] using law.2.1
  · intro x s live ctx
    obtain ⟨u,c,em,eg,law⟩ := available x s live ctx
    simpa only [Family.arr,em,eg] using law.2.2

end

variable {m V : Nat}

theorem rankLift {B : Ctx} (D : Formula language B F) (i : Kind) :
    formulaRank (D.weakenFree i) = formulaRank D := by
  have eq : D.weakenFree i = D.substitute (.map VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken i))) :=
    (@Formula.substituteMapped_of_renaming language B F (i::F) (fun j => .there j) D).symm
  rw [eq,formulaRank_subst]

theorem rankLaw (D : Desc F) : formulaRank (law D) + 1 ≤ formulaRank D + 6 := by
  simp only [law,point,pointM,pointG,formulaRank,rankLift]
  omega

def Ready (D : Desc F) (x : Tuple m (.raw::F)) (s : Base m V) : Prop :=
  ∀ z : Obj m, Within (s.coords 0) z →
    Methods tab (fun _ _ => False) s z (x .here) (payload (D.weakenFree Kind.raw) x z)

def issued (D : Desc F) (K : Book (.raw::F)) (m V : Nat) : Context (space m (.raw::F)) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s := BookAt K x s ∧ ∀ fs t, Rows tab fs s t V →
    Ready D ((space m (.raw::F)).act fs x) t
  keep := by
    intro x s t fs live h rows
    refine ⟨(declarations.context K m V).keep live h.1 rows,?_⟩
    intro gs w next
    have chain : Rows tab (gs ++ fs) s w V := by
      intro j hj
      rw [next j hj,rows j hj]
      simp [MoveReserve.through,List.foldr_append]
    simpa only [space,tupleSpace,env,MoveEntryOwner.rename_append] using h.2 (gs ++ fs) w chain

def produceCode (n : Nat) : Op :=
  .alloc (.shuffle [0] 2 (lawCode n)) (List.range (n + 1)) (.call 1 [0])

theorem provide (D : Desc F) (K : Book (.raw::F)) (Γ : List (Family (space m (.raw::F))))
    (wide : formulaRank D + 6 ≤ V) :
    Build (fun _ _ => False) (issued D K m V) Γ (atForm m (law D)) 27 (produceCode Γ.length) := by
  have cap : formulaRank (point D) + 2 ≤ V := by
    have := (rankLaw D).trans wide
    change formulaRank (point D) + 2 + 1 ≤ V at this
    omega
  let Z := .raw :: F
  apply allI (L := 24) (d := lawCode Γ.length) (p := point D) (β := base m Z) (σ := ident m Z)
    (Γ := Γ) (C := issued D K m V) cap
  rw [← show (Γ.map fun z => z.reindex (.fst (space m Z) (valueSpace tab m .raw))).length =
    Γ.length from List.length_map _]
  apply buildLaws
    (M := Family.bound .raw (pointM F) (base m Z) (ident m Z))
    (G := Family.bound .raw (pointG F) (base m Z) (ident m Z))
    (D := Family.bound .raw (D.weakenFree Kind.raw) (base m Z) (ident m Z))
    rfl rfl
  · change formulaRank (D.weakenFree Kind.raw) + 6 ≤ V
    rwa [rankLift]
  · rintro ⟨x,y⟩ s live h
    have ready := h.2 [] s (fun _ _ => rfl)
    have ready : Ready D x s := Eq.mp (congrArg (fun t : (space m Z).carrier => Ready D t s)
      ((space m Z).nil x)) ready
    exact ⟨y,x .here,rfl,rfl,ready y live.2⟩

variable {K : Book F} {Γ : Assumptions F} {L : Nat} {code : Op}

private theorem recast {s : Base m V} {Q : Obj m → Obj m → Prop} {u c : Obj m} {S T : Ty m}
    (h : Methods tab Q s u c S) (cv : Conv tab S T) : Methods tab Q s u c T :=
  ⟨h.1,fun r => (h.2.1 r).convert (.arr .same cv),
    fun r => (h.2.2 r).convert (.arr .same (.arr cv .same))⟩

def cutLawCode (n : Nat) (d : Op) :=
  Op.alloc (.shuffle [1,0] 2 d) (List.range (n+1)) (produceCode (n+1))

private theorem cutLaw {p : Form (.raw::F)} {K : Book (.raw::F)} {Γ : Assumptions (.raw::F)}
    (D : Desc F) (wide : formulaRank D + 6 ≤ V) (child : Scoped K (law D :: Γ) p m V L code) :
    Build (fun _ _ => False) (issued D K m V) (stack m Γ) (atForm m p)
      (cutCost 27 L) (cutLawCode Γ.length code) := by
  have w : (atForm m (law D)).rank + 1 ≤ V := (rankLaw D).trans wide
  have h := provide D K ((atForm m p).kont :: stack m Γ) wide
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine bind w h ?_
  intro x s E vs keep live paid book frame
  obtain ⟨v,_,rfl,token,rest⟩ := frame.uncons
  obtain ⟨k,tail,rfl,caller,old⟩ := rest.uncons
  exact Checked.shuffle (ys := [k,v]) rfl
    (child x s E (k::v::tail) keep live paid book.1 (.cons caller (.cons token old)))

/-- Allocate one outer name and bind its universal membership law.
The same declaration records all the relations in the finite list. -/
theorem outerLaw {p : Form F} {a : Raw F} (ha : valueTerm a = true)
    (D : Desc F) (rs : List (BinaryDesc F)) {R : Nat} (bound : R+6 ≤ V)
    (le : formulaRank D ≤ R) (all : ∀ b ∈ rs, formulaRank b ≤ R)
    (body : Scoped (.outer (.fvar .here) :: declare K a D rs)
      (law D :: liftHyps Kind.raw Γ) (p.weakenFree Kind.raw) m V L code) :
    Scoped K Γ p m V (cutCost 27 L+8) (.declare (cutLawCode Γ.length code)) := by
  have wide : R+2 ≤ V := by omega
  have cap : formulaRank D + 6 ≤ V := by omega
  have use := cutLaw D cap body
  rw [show (liftHyps Kind.raw Γ).length = Γ.length from List.length_map _] at use
  intro x s E vs keep live money book frame
  have here : Within (s.coords 0) (raw x a) := (arg m a ha).live live
  obtain ⟨t,f,g,run,h,key,_,_,owner,same⟩ := money.outerBirth D x wide
    (liveUpper (σ := x) (s := s) live)
  let σ : Tuple m F := (space m F).act [f] x
  let y := MoveLiveNest.nested (s.coords 0) s.coords D x
  have eq : Eq (α := (space m F).carrier) ((space m F).act [g,f] x) σ := same
  have there : (space m F).live σ t := by
    rw [← eq]
    exact (space m F).keep (x := x) live h.rows
  have current : BookAt K σ t := by
    rw [← eq]
    exact (declarations.context K m V).keep live book h.rows
  have small : Within (s.coords 0) (raw σ a) := by
    unfold σ
    rw [raw_move x [f] a,here.fix (A := tab) f key.crit.ge]
    exact here
  have ok := issueBook (K := K) (x := x) (s := t) ha key owner current there small rs le all
  have moved := frame.keep keep h.rows
  have actual : Eq (α := (space m F).carrier) (@Space.act tab m (space m F) [g,f] x) (@σ) := same
  rw [types_act,actual] at moved
  obtain ⟨k,rest,rfl,caller,old⟩ := moved.uncons
  refine Checked.advance h.drop ?_
  refine use (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) run ⟨ok,?_⟩
    (.cons (keep.convert caller (.kont (read_lift tab p (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))
  intro fs w rows z fit
  change Tuple m F at x
  have shifted : Within (w.coords 0) (rename tab fs y) :=
    rows.live (X := MoveEntryOwner.obj tab m) (x := y) owner
  unfold y at shifted
  rw [MoveLiveNest.rename_nested] at shifted
  have h := methods (fun _ _ => False) (by omega) ((key.keep rows).handle le) shifted fit
  let W : Tuple m (.raw::F) → Prop := fun ρ =>
    Methods tab (fun _ _ => False) w z (ρ .here) (payload (D.weakenFree Kind.raw) ρ z)
  refine Eq.mpr (congrArg W (cons_map tab fs y σ)) ?_
  change Methods tab (fun _ _ => False) w z (rename tab fs y)
    (payload (D.weakenFree Kind.raw)
      (cons (rename tab fs y) ((env tab m F).act fs ((env tab m F).act [f] x))) z)
  unfold y
  rw [MoveLiveNest.rename_nested,← MoveLiveNest.env_rebase tab fs f x]
  exact recast h (read_lift tab D (cons z (empty m)) _ _).symm

end Q5Bounds.Q5.Lower.ScopedFinite
