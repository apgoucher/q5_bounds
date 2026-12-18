import Q5Bounds.Q5.Lower.GraphTransfer

/-! # Hiding the image tuple in the graph reflection law

The internal proof works on pairs of parameters. Its public predicate
has just the original parameters and a cutoff. Conversion is needed
under the existential, after any further motion of the assignment.
-/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Value Within rename)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt guardAt small_iff)
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
variable {F U : Ctx} {i : Kind} {m V d e rank : Nat} {j : Fin (V+1)}

open MoveLiveNest (Strong)
open MoveEntryDecoder (VectorAt)
open private LaverWA0.MoveLive.testNumber from Q5Bounds.Compiler.Types

private theorem chain {a b c : Ty m} (h : Conv tables a b)
    (k : Conv tables b c) : Conv tables a c := by
  induction h generalizing c with
  | same => exact k
  | kont a ih => cases k with
    | same => exact .kont a
    | kont b => exact .kont (ih b)
  | arr a b ia ib => cases k with
    | same => exact .arr a b
    | arr l r => exact .arr (ia l) (ib r)
  | pair a b ia ib => cases k with
    | same => exact .pair a b
    | pair l r => exact .pair (ia l) (ib r)
  | either a b ia ib => cases k with
    | same => exact .either a b
    | either l r => exact .either (ia l) (ib r)
  | all a b f ih =>
    generalize eq : Ty.all _ _ _ _ = v at k
    cases k <;> try contradiction
    · rw [← eq]; exact .all a b f
    · rename_i l r g
      injection eq
      subst_vars
      rename_i h₁ _ h₂ _
      rw [← eq_of_heq h₁, ← eq_of_heq h₂] at r g
      exact .all (a.trans l) (b.trans r) fun fs y => ih fs y (g fs y)
  | someValue a b f ih =>
    generalize eq : Ty.someValue _ _ _ _ = v at k
    cases k <;> try contradiction
    · rw [← eq]; exact .someValue a b f
    · rename_i l r g
      injection eq
      subst_vars
      rename_i h₁ _ h₂ _
      rw [← eq_of_heq h₁, ← eq_of_heq h₂] at r g
      exact .someValue (a.trans l) (b.trans r) fun fs y => ih fs y (g fs y)
  | suspended a b f =>
    generalize eq : Ty.suspended _ _ _ = v at k
    cases k <;> try contradiction
    · rw [← eq]; exact .suspended a b f
    · rename_i l r g
      injection eq
      subst_vars
      rename_i h₁ _ h₂ _
      rw [← eq_of_heq h₁, ← eq_of_heq h₂] at r g
      exact .suspended (a.trans l) (b.trans r) fun fs => (f fs).trans (g fs)

private theorem rawVerdict (a : Desc F) (x : Tuple m F) :
    verdict (.someValue .raw a (empty m) x) = none := by
  have h : ¬Arithmetic (.existsE .raw a) := fun h => by cases h.1
  exact if_neg h

private theorem guardConv (P : Form (.raw::U)) (ρ : Actual U F)
    (c : Raw F) (x : Tuple m F) (z : Obj m) :
    Conv tables
      (read (((below (.fvar .here) (c.weakenFree Kind.raw)).conj (pullNext P ρ)).abstractFreeTop)
        (cons z (empty m)) x)
      (.pair (.small z (raw x c)) (read P (empty m) (cons z (arguments ρ x)))) := by
  apply chain (read_abstract tables _ (empty m) x z)
  refine Conv.pair ?_ (read_next P ρ (fun _ => valueTerm_all _) x z)
  have h := read_below (cons z x) (.fvar .here) (c.weakenFree Kind.raw) rfl (valueTerm_all _)
  rw [raw_lift] at h
  rw [show read (below (.fvar .here) (c.weakenFree Kind.raw)) (empty m) (cons z x) =
    .small z (raw x c) from h]
  exact .same

private theorem boundConv {H : Ctx} (P : Form (.raw::U)) (ρ : Actual U F) (η : Actual U H)
    (c : Raw F) (u : Raw H) (x : Tuple m F) (y : Tuple m H)
    (hit : raw x c = raw y u)
    (args : Eq (α := Tuple m U) (arguments ρ x) (arguments η y)) :
    Conv tables (read (bounded c (pullNext P ρ)) (empty m) x)
      (read (bounded u (pullNext P η)) (empty m) y) := by
  unfold bounded
  refine Conv.someValue ?_ ((rawVerdict _ x).trans (rawVerdict _ y).symm) ?_
  · simp only [Formula.abstractFreeTop,formulaRank_subst,formulaRank,pullNext,inst,
      Formula.substituteFree,below]
  intro fs z
  have nil : Eq (α := Tuple m []) ((space m []).act fs (empty m)) (empty m) := by
    funext i v; cases v
  let x' : Tuple m F := (space m F).act fs x
  let y' : Tuple m H := (space m H).act fs y
  have guard : raw x' c = raw y' u := by dsimp [x',y']; rw [raw_move,raw_move,hit]
  have ag : Eq (α := Tuple m U) (arguments ρ x') (arguments η y') := by
    dsimp [x',y']
    rw [arguments_move ρ (fun _ => valueTerm_all _) x fs,
      arguments_move η (fun _ => valueTerm_all _) y fs,args]
  have start := guardConv P ρ c x' z
  rw [guard,ag] at start
  unfold atBody
  change Eq (α := Tuple m []) ((MoveEntryOwner.env tables m []).act fs (empty m)) (empty m) at nil
  rw [nil]
  exact chain start (guardConv P η u y' z).symm

private theorem lawConv (P : Form (.raw::U)) (ρ : Actual U F)
    (c : Raw F) (x : Tuple m F) (r D : Position m)
    (y : Tuple m U) (hit : raw x c = bare r) :
    Conv tables (read (graphLaw c P ρ) (empty m) x)
      (read (GraphEntry.law P) (empty m) (GraphEntry.fill r D (arguments ρ x) y)) := by
  have a := GraphEntry.left r D (arguments ρ x) y
  refine Conv.arr ?_ (boundConv P ρ _ c _ x _ hit a.symm)
  let p : Form U := P.existsFreeTop Kind.raw
  have b := read_inst p (GraphEntry.pick (U := U) false) (fun _ => rfl)
    (GraphEntry.fill r D (arguments ρ x) y)
  rw [a] at b
  exact chain (read_inst p ρ (fun _ => valueTerm_all _) x) b.symm

def HasCut (C : Scope F V) (j : Fin (V+1)) (rank : Nat) (c : Raw F) :=
  ∀ m x s, (C m).holds x s →
    ∃ (b : VectorAt m V), ∃ a p w q r J G J₀,
      Strong tables b rank s a ∧ Installed tables s j p w q r (b 0) J G J₀ ∧ raw x c = bare r

def marks (c : Raw F) (ρ : Actual U F) :=
  (indices U).map fun i => Gate.mark (ρ i) c

def reflect (P : Form (.raw::U)) (c : Raw F) (ρ : Actual U F) :=
  guardList (marks c ρ) (graphLaw c P ρ)

open GraphEntry in
theorem reflect_intro {C : Scope F V} {c : Raw F} (P : Form (.raw::U)) (ρ : Actual U F)
    (cut : HasCut C j rank c) (reach : j.val = rank+2) (le : formulaRank P ≤ rank)
    (wide : formulaRank (reflect P c ρ) ≤ V) (closed : ∀ _ : Variable U .cls, False) :
    Claim C (reflect P c ρ) (9 + 3 * (indices U).length) := by
  have n : (marks c ρ).length = (indices U).length := List.length_map _
  rw [← n]
  apply guardList_intro _ wide
  intro B ok
  refine ⟨graphCode 0,fun m => ?_⟩
  intro x s E vs keep _ paid ctx frame
  obtain ⟨k,_,rfl,caller,nilFrame⟩ := frame.uncons
  cases nilFrame
  change Tuple m F at x
  obtain ⟨base,all⟩ := ok m x s ctx
  obtain ⟨b,a,p,w,q,r,J,G,J₀,strong,win,hit⟩ := cut m x s base
  have fit (i : Variable U .raw) : Within r (arguments ρ x i) := by
    have h : IsSmallAt V (raw x (ρ i)) (raw x c) :=
      all (.mark (ρ i) c) (List.mem_map_of_mem (f := fun a => Gate.mark (ρ a) c) (covers i))
    rw [hit] at h
    exact (small_iff (c := bare r) rfl).mp h
  obtain ⟨y,ag,_⟩ := win.parameters (τ := arguments ρ x) fit closed
  have clear (v : Bool) : ClearArgs (pick (U := U) v) := fun _ => rfl
  have book : (graphContext j rank old outerCut (clear false) (clear true)).holds
      (fill r (b 0) (arguments ρ x) y) s := by
    refine ⟨⟨_,_,_,_,_,_,_,_,win,rfl,rfl,?_⟩,_,_,strong,rfl⟩
    rw [left,right]
    exact ag
  have actual := keep.convert caller (.kont (lawConv P ρ c x r (b 0) y hit))
  exact graphPull (Γ := []) (c := old) (d := outerCut) P (clear false) (clear true)
    rfl rfl reach le (fill r (b 0) (arguments ρ x) y) s E [k] keep
    (windowLive win _ y fit ag) paid book (.cons actual .nil)

end Q5Bounds.Q5.Lower.GraphKit
