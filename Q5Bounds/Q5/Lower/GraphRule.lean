import Q5Bounds.Q5.Lower.ReflectBack
import Q5Bounds.Q5.Lower.ReserveClauses

/-! # Reflection as a saved implication

The two sides of the implication use different tuples of parameters.
The premise holds at the large guard for the images of the arguments.
Its witness is opened only inside the saved body, after all intervening
changes to the caller's environment.
-/
namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveLiveNest (guardAt IsSmallAt)
open MoveLive MoveLive.Source
open MoveGraphRadiusKey (key route_key)
open MoveReserve (through rebase)
open ScopeSupportFibres (Position)

variable {F U : Ctx} {Γ : Assumptions F} {c d : Raw F}
    {m V : Nat} {s : Base m V}
    {σ : Tuple m F} {τ υ : Tuple m U} {j : Fin (V+1)}
    {J G J₀ : Nat} {ρ η : Actual U F} {p w q r D : Position m}

theorem Follows.keep (h : Follows (key D J) τ υ) (fs : List Nat) :
    Follows (key (through tables fs D) (rebase tables m fs J))
      ((space m U).act fs τ) ((space m U).act fs υ) := by
  refine ⟨fun i => ?_,fun i => ?_,h.closed⟩
  · rw [← route_key]
    exact (h.edge i).keep fs
  · exact congrArg (rename tables fs) (h.same i)

/-- The two guarded names and the graph references remain attached
to the actual assignment, including after entry into a saved closure. -/
def reflected (j : Fin (V+1)) (c d : Raw F) (u : ClearArgs ρ) (v : ClearArgs η) :
    Context (space m F) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s := ∃ p w q r D J G J₀,
    Installed tables s j p w q r D J G J₀ ∧
    guardAt V (raw x c) = some r ∧ guardAt V (raw x d) = some D ∧
    Follows (key D G) (arguments ρ x) (arguments η x)
  keep := by
    intro x s t fs _ h rows
    change Tuple m F at x
    obtain ⟨_,_,_,_,_,_,_,_,win,old,newer,agree⟩ := h
    refine ⟨_,_,_,_,_,_,_,_,win.keep (t := t) (fs := fs)
      (fun i _ => rows i (Nat.le_of_lt_succ i.isLt)),?_,?_,?_⟩
    · rw [raw_move x fs c,MoveLiveNest.guardAt_rename,old]; rfl
    · rw [raw_move x fs d,MoveLiveNest.guardAt_rename,newer]; rfl
    · rw [arguments_move ρ u x fs,arguments_move η v x fs]
      exact agree.keep fs

private abbrev firstVar {F : Ctx} : Raw (.raw::F) := .fvar .here

/-- Take apart an existential, then its conjunction. Read the smallness
token before discarding it. Keep the original predicate field and caller. -/
def reflectCode : Op :=
  .shuffle [1,0] 2 (.openWitness (.fields
    (.shuffle [] 0 (.shuffle [] 1 (.declare send)))))

def reflectedLaw (c d : Raw F) (P : Form (.raw::U)) (ρ η : Actual U F) : Form F :=
  (bounded d (pullNext P η)).imp (bounded c (pullNext P ρ))

theorem reflectBody (P : Form (.raw::U)) (u : ClearArgs ρ) (v : ClearArgs η)
    (hc : valueTerm c = true) (hd : valueTerm d = true)
    (reach : formulaRank P + 1 < j.val) :
    Build (fun _ _ => False) (reflected (m := m) j c d u v)
      (stack m (bounded d (pullNext P η) :: Γ)) (atForm m (bounded c (pullNext P ρ)))
      0 reflectCode := by
  intro x s E vs _ live _ book frame
  change Tuple m F at x
  obtain ⟨_,_,_,r,D,_,_,_,win,old,newer,agree⟩ := book
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨a,rest,rfl,request,_⟩ := tail.uncons
  let cond := below (firstVar (F := F)) (d.weakenFree Kind.raw)
  refine Checked.shuffle (ys := [a,k]) rfl ?_
  refine Checked.openWitness (p := (cond.conj (pullNext P η)).abstractFreeTop)
    (β := empty m) (σ := x) request ?_
  intro H keep prior y b _ body
  have actual := keep.convert body
    (read_abstract tables (cond.conj (pullNext P η)) (empty m) x y)
  refine Checked.fields (S := (atForm m cond).run (cons y x))
      (T := read (pullNext P η) (empty m) (cons y x)) actual ?_
  intro I stable prev l a mark proof
  have guardEq := read_below (cons y x) firstVar (d.weakenFree Kind.raw) rfl
    (clearLift _ hd Kind.raw)
  rw [raw_lift] at guardEq
  unfold cond at mark
  rw [guardEq] at mark
  refine Checked.reveal (j := 0) rfl mark ?_
  intro known
  refine Checked.shuffle (ys := []) rfl ?_
  exact win.reflectBack P reach hc ((arg m c hc).live live) old u agree
    ((MoveLiveNest.small_iff newer).mp known) stable
    (stable.convert proof (read_next P η v x y)) (prev _ _ _ (prior _ _ _ caller))

theorem reflectOpen (P : Form (.raw::U)) (u : ClearArgs ρ) (v : ClearArgs η)
    (hc : valueTerm c = true) (hd : valueTerm d = true)
    (reach : formulaRank P + 1 < j.val)
    (wide : formulaRank (reflectedLaw c d P ρ η) ≤ V) :
    Build (fun _ _ => False) (reflected (m := m) j c d u v) (stack m Γ)
      (atForm m (reflectedLaw c d P ρ η)) 3 (lambda (stack m Γ).length reflectCode) := by
  exact arrowContext (Γ := Γ) (L := 0) wide (reflectBody P u v hc hd reach)

end Q5Bounds.Q5.Lower
