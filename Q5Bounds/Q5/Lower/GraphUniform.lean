import Q5Bounds.Q5.Lower.GraphTests

/-! # One grade for every instance of a transfer or reflection test -/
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

open GraphSetup (names)
open GraphEntry (slots)
variable {child l : Nat}
abbrev shared (j : Fin (V+1)) (rank child l : Nat) : Scope names V :=
  fun m => GraphSetup.context m j rank child l

def enlarge (C : Scope F V) : (U : Ctx) → Scope (U ++ F) V
  | [] => C
  | i::U => lift (enlarge C U) i

theorem quantify_rank (F U : Ctx) (a : Form (U ++ F)) :
    formulaRank (quantify F U a) = formulaRank a + 2 * U.length := by
  induction U with
  | nil => simp [quantify]
  | cons i U ih =>
    rw [quantify,ih]
    simp only [Formula.forallFreeTop,formulaRank,Formula.abstractFreeTop,formulaRank_subst,
      List.length_cons]
    omega

theorem quantify_intro {C : Scope F V} (U : Ctx) (a : Form (U ++ F))
    (wide : formulaRank (quantify F U a) ≤ V)
    (body : Claim (enlarge C U) a d) :
    Claim C (quantify F U a) (d + 3 * U.length) := by
  induction U generalizing d with
  | nil => exact body
  | cons i U ih =>
    rw [quantify] at wide ⊢
    have sub : formulaRank a.abstractFreeTop + 2 ≤ V := by
      rw [quantify_rank,Formula.forallFreeTop,formulaRank] at wide
      omega
    rw [enlarge] at body
    refine Claim.raise (ih _ wide (Claim.all body sub)) ?_
    simp only [cutCost,List.length_cons]
    omega

theorem guardRank (gs : List (Gate F)) (p : Form F) :
    formulaRank (guardList gs p) = formulaRank p + 2 * gs.length := by
  induction gs with
  | nil => simp [guardList]
  | cons g gs ih =>
    rw [guardList,formulaRank,ih,List.length_cons]
    have lo : formulaRank g.test = 0 := by cases g <;> rfl
    omega

theorem moveRank (P : Form U) :
    formulaRank (moveTest P) =
      formulaRank P + 2 + 2 * (indices U).length + 2 * (slots U).length := by
  unfold moveTest transfer
  rw [quantify_rank,guardRank]
  simp only [links,List.length_map,inst,Formula.substituteFree,formulaRank,formulaRank_subst]
  omega

theorem reflectRank (P : Form (.raw::U)) :
    formulaRank (reflectTest P) =
      formulaRank P + 2 + 2 * (indices U).length + 2 * U.length := by
  unfold reflectTest reflect
  rw [quantify_rank,guardRank]
  simp only [marks,List.length_map,graphLaw,existence,bounded,inst,pullNext,
    Formula.substituteFree,Formula.existsFreeTop,Formula.abstractFreeTop,formulaRank,
    formulaRank_subst,below,sortRank]
  omega

theorem sharedKey (U : Ctx) :
    HasKey (enlarge (shared j rank child l) U) j (label U) := by
  induction U with
  | nil =>
    intro m x s h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,win,_,_,eq⟩ := h
    rw [eq]
    exact ⟨_,_,_,_,win.relay,rfl⟩
  | cons i U ih => exact fun m x s h => ih m ((tail m _ i).run x) s h

theorem sharedCut (U : Ctx) :
    HasCut (enlarge (shared j rank child l) U) j rank (cutAt U) := by
  induction U with
  | nil =>
    intro m x s h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,strong,_,win,_,_,eq⟩ := h
    rw [eq]
    exact ⟨_,_,_,_,_,_,_,_,_,strong,win,rfl⟩
  | cons i U ih => exact fun m x s h => ih m ((tail m _ i).run x) s h

theorem moveClaim (P : Form U) (closed : ∀ _ : Variable U .cls, False)
    (reach : j.val = rank+2) (le : formulaRank P ≤ rank)
    (wide : formulaRank (moveTest P) + 1 ≤ V) :
    Claim (shared j rank child l) (moveTest P)
      (9 + 3 * (indices U).length + 3 * (slots U).length) := by
  refine quantify_intro _ _ (Nat.le_of_succ_le wide) ?_
  have low := wide
  rw [moveTest,quantify_rank] at low
  refine transfer_intro _ _ _ (sharedKey (slots U)) (by omega) (by omega) ?_ (fun _ => rfl) closed
  rw [transfer,guardRank] at low
  omega

theorem reflectClaim (P : Form (.raw::U)) (closed : ∀ _ : Variable U .cls, False)
    (reach : j.val = rank+2) (le : formulaRank P ≤ rank)
    (wide : formulaRank (reflectTest P) + 1 ≤ V) :
    Claim (shared j rank child l) (reflectTest P)
      (9 + 3 * (indices U).length + 3 * U.length) := by
  refine quantify_intro _ _ (Nat.le_of_succ_le wide) ?_
  rw [reflectTest,quantify_rank] at wide
  exact reflect_intro _ _ (sharedCut U) reach le (by omega) closed

end Q5Bounds.Q5.Lower.GraphKit
