import Q5Bounds.Q5.Lower.ReserveReflection

/-!
# Open rules under the finite reserve

The source uses the same scope books and assignments as the unbounded
compiler. For a pull we record a rank bound at declaration, which
may be witnessed by any registered relation of adequate rank.
-/

namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt)
open MoveLive MoveLive.Source

local notation "tab" => Q5Bounds.tables
variable {F U : Ctx} {K : Book F} {Γ : Assumptions F} {c u : Raw F}
    {B : BinaryDesc F} {m V : Nat} {L : Nat} {code : Op}

def Scoped (K : Book F) (Γ : Assumptions F) (p : Form F) (m V d : Nat) (code : Op) :=
  Build (fun _ _ => False) (declarations.context K m V) (stack m Γ) (atForm m p) d code

theorem arrowContext {p q : Form F} {C : Context (space m F) V}
    (wide : formulaRank (.imp p q) ≤ V)
    (child : Build (fun _ _ => False) C (stack m (p :: Γ)) (atForm m q) L code) :
    Build (fun _ _ => False) C (stack m Γ) (atForm m (.imp p q))
      (cutCost 0 L) (lambda (stack m Γ).length code) := by
  let S := atForm m p
  let T := atForm m q
  change Build _ _ _ (S.arr T) _ _
  refine saveBody (S := S.arr T) (Γ := (S.arr T).kont :: stack m Γ) wide (fun _ => trivial) ?_ ?_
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

theorem arrowIn {p q : Form F} (wide : formulaRank (.imp p q) ≤ V)
    (child : Scoped K (p :: Γ) q m V L code) :
    Scoped K Γ (.imp p q) m V (cutCost 0 L) (lambda (stack m Γ).length code) :=
  arrowContext (Γ := Γ) wide child

/-- The decoder serves the descriptor and every registered relation. -/
theorem outer {p : Form F} {a : Raw F} (ha : valueTerm a = true)
    (D : Desc F) (rs : List (BinaryDesc F)) {R : Nat} (wide : R+2 ≤ V)
    (le : formulaRank D ≤ R) (all : ∀ b ∈ rs, formulaRank b ≤ R)
    (body : Scoped (.outer (.fvar .here) :: declare K a D rs)
      (liftHyps Kind.raw Γ) (p.weakenFree Kind.raw) m V L code) :
    Scoped K Γ p m V (L+8) (.declare code) := by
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
  exact body (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) run ok
    (.cons (keep.convert caller (.kont (read_lift tab p (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))

def collectCode : Op :=
  .shuffle [1,0] 2 (.fields (.shuffle [] 0
    (.shuffle [] 1 (.openWitness (.declare send)))))

theorem collectOpen (active : Record.outer c ∈ K) (reg : Record.registered c B ∈ K)
    (hc : valueTerm c = true) (hu : valueTerm u = true)
    (wide : formulaRank (collectSequent c B u) ≤ V) :
    Scoped K Γ (collectSequent c B u) m V 3 (lambda (stack m Γ).length collectCode) := by
  refine arrowIn (L := 0) wide ?_
  intro x s E vs _ live _ book frame
  change Tuple m F at x
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,rest,rfl,pair,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.fields (S := (atForm m (below u c)).run x)
    (T := (atForm m (someWitness B u)).run x) pair ?_
  intro G _ prior a b small someW
  rw [read_below x u c hu hc] at small
  refine Checked.reveal (j := 0) rfl small ?_
  intro known
  refine Checked.shuffle (ys := []) rfl ?_
  refine Checked.openWitness (p := (atWitness B u).abstractFreeTop)
    (β := empty m) (σ := x) someW ?_
  intro H keep old y value young proof
  have actual := keep.convert proof (read_abstract tab (atWitness B u) (empty m) x y)
  have typed : Registered x (raw x c) B s := localFact book reg
  obtain ⟨r,d,q,key,le,hit,align⟩ := typed (localFact book active).2
  exact collect hc hu ((arg m c hc).live live) key hit le keep young known align actual
    (old _ _ _ (prior _ _ _ caller))

def pullFormula (c : Raw F) (p : Form (.raw::U)) (ρ : Actual U F) : Form F :=
  ((pullNext p ρ).existsFreeTop Kind.raw).imp (bounded c (pullNext p ρ))

def pullCode : Op := .shuffle [1,0] 2 (.openWitness (.declare send))

theorem pullOpen (active : Record.outer c ∈ K) (reg : Record.registered c B ∈ K)
    (hc : valueTerm c = true) (p : Form (.raw::U)) (ρ : Actual U F)
    (ok : ClearArgs ρ) (anchor : Anchored K c ρ) (le : formulaRank p ≤ formulaRank B)
    (wide : formulaRank (pullFormula c p ρ) ≤ V) :
    Scoped K Γ (pullFormula c p ρ) m V 3 (lambda (stack m Γ).length pullCode) := by
  refine arrowIn (L := 0) wide ?_
  intro x s E vs _ live _ book frame
  change Tuple m F at x
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,rest,rfl,someW,_⟩ := tail.uncons
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.openWitness (p := (pullNext p ρ).abstractFreeTop)
    (β := empty m) (σ := x) someW ?_
  intro H keep old y value young proof
  have actual := keep.convert proof (read_abstract tab (pullNext p ρ) (empty m) x y)
  have typed : Registered x (raw x c) B s := localFact book reg
  obtain ⟨r,d,q,key,upper,hit,_⟩ := typed (localFact book active).2
  exact pull hc ((arg m c hc).live live) key hit (le.trans upper) keep young ok
    (anchoredLive anchor book hit) actual (old _ _ _ caller)

end Q5Bounds.Q5.Lower
