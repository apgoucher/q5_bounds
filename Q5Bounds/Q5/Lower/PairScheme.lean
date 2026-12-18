import Q5Bounds.Q5.Lower.ScopedFinite
import Q5Bounds.Compiler.Bisimulation

/-!
# Literal unordered pairs on a finite grid

Issue both upper bounds at the same declaration. When the caller later
specialises the membership law, case analysis on the two equalities
recovers precisely the smallness mark needed to pack a member.
-/
namespace Q5Bounds.Q5.Lower.PairScheme

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive MoveLive.Source ScopedFinite
open MoveEntryOwner (Tuple Within rename env)
open MoveLiveNest (IsSmallAt)
open private Q5Bounds.Q5.Lower.ScopedFinite.recast Q5Bounds.Q5.Lower.ScopedFinite.cutLaw
  from Q5Bounds.Q5.Lower.ScopedMethods
open private LaverWA0.RawRelationCodes.pairMembers from Q5Bounds.Compiler.Bisimulation
local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F}
  {m V L : Nat} {child : Op}

private def markCode : Op := .shuffle [] 0 (.mark (.call 2 [0]))

/-- The two case branches execute the same code. Each uses the equality
at the top of the stack to transport its own mark. -/
private theorem markOfEither (u a b c : Raw F)
    (left : Record.small a c ∈ K) (right : Record.small b c ∈ K) :
    Scoped K (((Formula.equal u a).disj (.equal u b)) :: Γ) (below u c) m V 0
      (.shuffle [1,0] 2 (.cases markCode markCode)) := by
  intro x s E vs _ live _ book frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨d,_,rfl,choice,_⟩ := tail.uncons
  have owner : Within (s.coords 0) (raw x c) := (arg m c (valueTerm_all c)).live live
  change E s (.kont ((atForm m (below u c)).run x)) k at caller
  rw [read_below x u c (valueTerm_all u) (valueTerm_all c)] at caller
  refine Checked.shuffle (ys := [d,k]) rfl (Checked.cases choice ?_ ?_)
  · intro G _ old _ proof
    refine Checked.equate (β := empty m) (σ := x) (j := 0) u a (valueTerm_all _) (valueTerm_all _)
      rfl proof ?_
    intro same
    have mark : IsSmallAt V (raw x u) (raw x c) := by
      rw [show raw x u = raw x a from same]
      exact localFact (K := K) (x := x) (s := s) book left
    refine Checked.mark mark owner ?_
    intro J _ up receipt
    exact Checked.call rfl rfl (up _ _ _ (old _ _ _ caller)) (.ret receipt)
  · intro G _ old _ proof
    refine Checked.equate (β := empty m) (σ := x) (j := 0) u b (valueTerm_all _) (valueTerm_all _)
      rfl proof ?_
    intro same
    have mark : IsSmallAt V (raw x u) (raw x c) := by
      rw [show raw x u = raw x b from same]
      exact localFact (K := K) (x := x) (s := s) book right
    refine Checked.mark mark owner ?_
    intro J _ up receipt
    exact Checked.call rfl rfl (up _ _ _ (old _ _ _ caller)) (.ret receipt)

/-- An outer declaration may designate two old arguments at once.
Both are supported below the very same birth coordinate. -/
theorem aboveTwo {p : Form F} (a b : Raw F)
    (D : Desc F) (rs : List (BinaryDesc F)) {R : Nat} (bound : R+6 ≤ V)
    (le : formulaRank D ≤ R) (all : ∀ b ∈ rs, formulaRank b ≤ R)
    (body : Scoped (.small (b.weakenFree Kind.raw) (.fvar .here) :: .outer (.fvar .here) :: declare K a D rs)
      (law D :: liftHyps Kind.raw Γ) (p.weakenFree Kind.raw) m V L child) :
    Scoped K Γ p m V (cutCost 27 L+8) (.declare (cutLawCode Γ.length child)) := by
  have ha := valueTerm_all a
  have hb := valueTerm_all b
  have wide : R+2 ≤ V := by omega
  have cap : formulaRank D + 6 ≤ V := by omega
  have use := Q5Bounds.Q5.Lower.ScopedFinite.cutLaw D cap body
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
  have hereB : Within (s.coords 0) (raw x b) := (arg m b hb).live live
  have smallB : Within (s.coords 0) (raw σ b) := by
    unfold σ
    rw [raw_move x [f] b,hereB.fix (A := tab) f key.crit.ge]
    exact hereB
  have okB := issueBook (K := K) (x := x) (s := t) hb key owner current there smallB rs le all
  have moved := frame.keep keep h.rows
  have actual : Eq (α := (space m F).carrier) (@Space.act tab m (space m F) [g,f] x) (@σ) := same
  rw [types_act,actual] at moved
  obtain ⟨k,rest,rfl,caller,old⟩ := moved.uncons
  refine Checked.advance h.drop ?_
  refine use (cons y σ) t E (k::rest) keep
    (extendLive (s := t) (x := σ) (y := y) there owner) run ⟨?_,?_⟩
    (.cons (keep.convert caller (.kont (read_lift tab p (empty m) σ y).symm))
      (liftFrame (Γ := Γ) keep σ y old))
  · intro fs w rows r hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact okB fs w rows _ (.tail _ (.tail _ (.head _)))
    exact ok fs w rows r tail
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
  exact Q5Bounds.Q5.Lower.ScopedFinite.recast h (read_lift tab D (cons z (empty m)) _ _).symm

private abbrev C₂ : Ctx := [.raw,.raw]
private abbrev C₃ : Ctx := .raw :: C₂
private abbrev C₄ : Ctx := .raw :: C₃
private def a : Raw C₂ := .fvar .here
private def b : Raw C₂ := .fvar (.there .here)
private def descriptor : Desc C₂ :=
  (.disj (.equal (.bvar .here) (.fvar .here)) (.equal (.bvar .here) (.fvar (.there .here))))
private def issuedPair : Book C₃ :=
  .small (b.weakenFree Kind.raw) (.fvar .here) :: .outer (.fvar .here) :: declare [] a descriptor []

private def u : Raw C₄ := .fvar .here
private def c : Raw C₄ := .fvar (.there .here)
private def l : Raw C₄ := .fvar (.there (.there .here))
private def r : Raw C₄ := .fvar (.there (.there (.there .here)))
private def hit : Form C₄ := .disj (.equal u l) (.equal u r)
private def present : Form C₄ := member u c
private def guard : Form C₄ := below u c
private def supplied : Form C₄ := (law descriptor).weakenFree Kind.raw
private def pointBook : Book C₄ := liftBook Kind.raw issuedPair
private def instanceCode : Op :=
  .alloc (.call 0 [1]) (List.range 3) (skip (.call 0 [2]))

/-- Specialise the actual law in the stack at the new argument. -/
private theorem atPoint (q : Form C₄) (wide : 44 ≤ V) :
    Scoped pointBook [q,supplied] (.iff present (.conj guard hit)) m V 3 instanceCode := by
  let body : Form (.raw::C₄) := .iff
    (member (.fvar .here) (.fvar (.there (.there .here))))
    (.conj (below (.fvar .here) (.fvar (.there (.there .here))))
      (.disj (.equal (.fvar .here) (.fvar (.there (.there (.there .here)))))
        (.equal (.fvar .here) (.fvar (.there (.there (.there (.there .here))))))))
  exact universalOut (K := pointBook) (Γ := [q,supplied]) (a := body) (m := m)
    (le_trans (by decide) wide) (hypothesis (n := 1) rfl) u rfl

private def projectCode (i : Nat) : Op :=
  bindCode 3 (skip instanceCode) (.fields (.call 2 [i]))
private def forwardCode : Op := lambda 1
  (bindCode 3 (skip (twoCuts 2 (projectCode 0) (.call 0 [1]) (.call 1 [0,2])))
    (.fields (.call 2 [1])))
private def reverseCode : Op := lambda 1
  (twoCuts 2 (projectCode 1) (twoCuts 2 (.shuffle [1,0] 2 (.cases markCode markCode))
      (.call 0 [1]) (.shuffle [1,0] 2 (.join (.call 1 [0])))) (.call 1 [0,2]))

private theorem forward (wide : 44 ≤ V) :
    Scoped pointBook [supplied] (.imp present hit) m V 15 forwardCode := by
  have law := iffPair.mp (atPoint (m := m) present wide)
  have use := (pairOut (le_trans (by decide) wide) law).1
  have recip : Scoped pointBook [present,supplied] present m V 0 (.call 0 [1]) :=
    hypothesis (n := 0) rfl
  have both := arrowOut (le_trans (by decide) wide) use recip
  exact arrowIn (Γ := [supplied]) (le_trans (by decide) wide)
    (pairOut (le_trans (by decide) wide) both).2

private theorem reverse (wide : 44 ≤ V) :
    Scoped pointBook [supplied] (.imp hit present) m V 15 reverseCode := by
  have law := iffPair.mp (atPoint (m := m) hit wide)
  have use := (pairOut (le_trans (by decide) wide) law).2
  have small := markOfEither (m := m) (V := V) (Γ := [supplied]) (K := pointBook) u l r c
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  have choice : Scoped pointBook [hit,supplied] hit m V 0 (.call 0 [1]) :=
    hypothesis (n := 0) rfl
  have both := pairIn (le_trans (by decide) wide) small choice
  exact arrowIn (Γ := [supplied]) (le_trans (by decide) wide)
    (arrowOut (le_trans (by decide) wide) use both)

private def members : Form C₄ := LaverWA0.RawRelationCodes.pairMembers
private def pointCode : Op :=
  twoCuts 1 forwardCode reverseCode (.shuffle [1,0] 2 (.join (.call 1 [0])))
private def universalCode (n : Nat) (code : Op) : Op :=
  .alloc (.shuffle [0] 2 code) (List.range (n+1)) (.call 1 [0])
private def witnessCode : Op :=
  .alloc (.wrap (.call 1 [0])) (List.range 2) (skip (universalCode 1 pointCode))
private def goal : Form C₂ := (members.forallFreeTop Kind.raw).existsFreeTop Kind.raw

private theorem result (wide : 44 ≤ V) :
    Scoped issuedPair [law descriptor] (goal.weakenFree Kind.raw) m V 27 witnessCode := by
  have pair : Scoped pointBook [supplied] members m V 21 pointCode :=
    iffPair.mpr (pairIn (le_trans (by decide) wide) (forward wide) (reverse wide))
  have law := universalIn (K := issuedPair) (Γ := [law descriptor]) (a := members)
    (le_trans (by decide) wide) pair
  let body : Form (.raw::C₄) :=
    .iff (member (.fvar .here) (.fvar (.there .here)))
      (.disj (.equal (.fvar .here) (.fvar (.there (.there (.there .here)))))
        (.equal (.fvar .here) (.fvar (.there (.there (.there (.there .here)))))))
  exact witnessIn (a := body.forallFreeTop Kind.raw) (le_trans (by decide) wide)
    (.fvar .here) rfl law

/-- Both arguments arrive as formal inputs. The declaration then binds
the guarded law, before returning the owner and its unguarded law. -/
def code : Op := universalCode 0 (universalCode 0 (.declare (cutLawCode 0 witnessCode)))

theorem unorderedPairs (wide : 44 ≤ V) :
    Scoped [] [] RawRelationCodes.unorderedPairs m V 44 code := by
  have pair := aboveTwo (K := []) (Γ := []) (m := m) (p := goal) a b descriptor [] (R := 4)
    (le_trans (by decide) wide) (by decide) (by simp) (result wide)
  have inner := universalIn (K := []) (Γ := []) (a := goal) (le_trans (by decide) wide) pair
  exact universalIn (K := []) (Γ := []) (a := goal.forallFreeTop Kind.raw)
    (le_trans (by decide) wide) inner

theorem certificate :
    ∃ op, ∀ m V, 50 ≤ V → Scoped [] [] RawRelationCodes.unorderedPairs m V 50 op := by
  refine ⟨code, ?_⟩
  intro m V wide x s E vs keep live paid
  exact unorderedPairs (le_trans (by decide) wide) x s E vs keep live (paid.shorten (by decide))

end Q5Bounds.Q5.Lower.PairScheme
