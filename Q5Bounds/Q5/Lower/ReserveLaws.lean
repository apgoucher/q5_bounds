import Q5Bounds.Q5.Lower.ReserveClauses

/-!
# The two directions of a stored declaration

The methods are adapted from Compiler/Allocation.lean. Each allocated
body gets a fixed number of points in its own saved grid. At the call
the original proof and guard can be supplied by distinct slots.
-/

namespace Q5Bounds.Q5.Lower

open LaverWA0 MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Tuple Within rename env)
open MoveEntryReserve (idle)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt moved)
open MoveLiveNest (nested Handle rename_nested env_rebase vector_first)
open MoveReserve (through rebase)

def Methods (A : BinaryFamily) {m V} (Q : Obj m → Obj m → Prop) (s : Base m V)
    (x c : Obj m) (P : Ty m) : Prop :=
  (Reserve A 3 s → Produces A Q s (.arr (.mem x c) (.small x c)) idle (give project)) ∧
  (Reserve A 3 s → Produces A Q s (.arr (.mem x c) P) idle (give (.unpack 0 1))) ∧
  (Reserve A 9 s → Produces A Q s (.arr (.small x c) (.arr P (.mem x c))) idle (give saveGuard))

variable {A : BinaryFamily} {m V : Nat} {s : Base m V} {Q : Obj m → Obj m → Prop}
    {a : Nat} {q : VectorAt m V} {p : Position m} {F : Ctx} {D : Desc F}
    {σ : Tuple m F} {x : Obj m}

private theorem nestedMap (A : BinaryFamily) (fs : List Nat) (a : Nat)
    (D : Desc F) (σ : Tuple m F) (x : Obj m) :
    (payload D ((env A m F).act [a] σ) x).map A fs =
      payload D ((env A m F).act [rebase A m fs a] ((env A m F).act fs σ)) (rename A fs x) := by
  rw [payload_map A fs D ((env A m F).act [a] σ) x]
  exact congrArg (fun ρ : Tuple m F => payload D ρ (rename A fs x)) (env_rebase A fs a σ).symm

/-- A saved implication always has positive rank. Its pivot therefore
fixes parameters below the class frontier as well as the raw ones. -/
private theorem implicationHigh {S T : Ty m} {E : Evidence m V} {k : Cell}
    {R : Nat} {body : Op} (keep : Keeps A E) (wide : (Ty.arr S T).rank ≤ V)
    (paid : Reserve A (cutCost 0 R) s) (caller : E s (.kont (.arr S T)) k)
    (fixed : ∀ f, (s.coords (high V)).val ≤ signature m f →
      (Ty.arr S T).map A [f] = .arr S T)
    (inner : ∀ u : Base m V, u.coords = s.coords → Reserve A R u → Implements A Q u (.arr S T) idle body []) :
    Checked A Q E s (.alloc body [] (.call 1 [0])) [k] := by
  let i : Fin (V+1) := ⟨(Ty.arr S T).rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,f,push,_,held⟩ := paid.save i
  have upper : (s.coords (high V)).val ≤ signature m f := by
    rw [push.critical]
    apply s.ordered.monotone
    change min 1 V ≤ (Ty.arr S T).rank
    exact (Nat.min_le_left 1 V).trans (callable_pos (S := .arr S T) trivial)
  refine allocate (T := .arr S T) (caps := []) keep push rfl trivial rfl
    (fun _ h => nomatch h) (inner u (funext push.rightRows) held) ?_
  intro G _ old value
  have moved := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
  change E t (.kont ((Ty.arr S T).map A [f])) k at moved
  rw [fixed f upper] at moved
  exact Checked.call rfl rfl (old _ _ _ moved) (.ret value)

/-- The owner's first coordinate bounds the whole captured tuple.
Decoding maps this coordinate to the current class frontier even if
the member guard is much lower. -/
private theorem nestedFix (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x)
    (f : Nat) (hi : (s.coords (high V)).val ≤ signature m f) :
    (payload D ((env A m F).act [a] σ) x).map A [f] =
      payload D ((env A m F).act [a] σ) x := by
  let X := env A m F
  have old : X.live σ (q (high V)) := by
    rw [← vector_first (p := p) (q := q)]
    exact owner.2
  have current : X.live (X.act [a] σ) (s.coords (high V)) := by
    have row := key.row (high V) (by change min 1 V ≤ formulaRank D + 1; omega)
    rw [row]
    intro i j
    refine X.keep old [a] ?_ j
    change (ScopeSupportFibres.move A m a (q (high V))).val < m
    rw [← row]
    exact Nat.lt_of_le_of_lt ((s.rows _).trans s.bounded) s.inside
  have low : (s.coords 0).val ≤ signature m f :=
    Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
  rw [payload_map A [f] D ((env A m F).act [a] σ) x,live.fix f low]
  exact congrArg (fun ρ : Tuple m F => payload D ρ x) (X.fix current f hi)

private theorem nestedUnpackBody (x : Obj m) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) :
    Implements A Q s (.arr (.mem x (nested p q D σ)) (payload D ((env A m F).act [a] σ) x))
      idle (.unpack 0 1) [] := by
  intro gs w image _ G _ _ args inputs
  have key' := key.keep (fun j _ => image.row j)
  have live := atImage owner image
  rw [rename_nested] at live
  simp only [Ty.map,nestedMap,rename_nested] at inputs
  cases inputs with
  | imp receipt caller =>
    exact Checked.unpackNested rfl rfl key' live receipt caller

private theorem nestedIssueBody (reserve : Reserve A 3 s) (mark : Cell) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ)))
      idle issueCode [(.small x (nested p q D σ),mark)] := by
  intro gs w image paid G keep cap args inputs
  have key' := key.keep (fun j _ => image.row j)
  have good := atImage owner image
  rw [rename_nested] at good
  have here := atImage live image
  have bound := cap (.small x (nested p q D σ),mark) (.head _)
  simp only [Ty.map,nestedMap,rename_nested] at inputs
  simp only [Ty.map,rename_nested] at bound
  cases inputs with
  | imp field caller =>
    obtain ⟨t,u,f,push,_,_⟩ := (reserve.keep image).save (L := 0) (R := 0) 0
    refine Checked.packNested (l := 2) rfl field key' good rfl bound push ?_
    intro H _ old token
    have movedK := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    simp only [Ty.map,here.fix (A := A) f (lower push),good.fix (A := A) f (lower push)] at movedK
    exact Checked.call rfl rfl (old _ _ _ movedK) (.ret token)

private theorem nestedPackBody (reserve : Reserve A 6 s) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (.small x (nested p q D σ))
      (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ))))
      idle saveGuard [] := by
  intro gs w image paid G keep _ args inputs
  let τ : Tuple m F := (env A m F).act gs σ
  let y := rename A gs x
  let c := nested (through A gs p) (moved A gs q) D τ
  let T := Ty.arr (payload D ((env A m F).act [rebase A m gs a] τ) y) (.mem y c)
  have key' := key.keep (fun j _ => image.row j)
  have good : Within (w.coords 0) c := by
    have h := atImage owner image
    rw [rename_nested] at h
    exact h
  have here : Within (w.coords 0) y := atImage live image
  have input : Supply G w (.arr (.small y c) T) args := by
    simp only [Ty.map,nestedMap,rename_nested] at inputs
    exact inputs
  cases input with
  | @imp _ _ mark k bound caller =>
    have fit : T.rank ≤ V := by
      obtain ⟨j,hj,_⟩ := key.spare
      simp only [T,Ty.rank,payload_rank D ((env A m F).act [rebase A m gs a] τ) y]
      omega
    let i : Fin (V+1) := ⟨T.rank,Nat.lt_succ_of_le fit⟩
    obtain ⟨t,u,f,push,_,held⟩ := (reserve.keep image).save (L := 0) (R := 3) i
    have inner := key'.keep (t := u) (fs := []) (fun j _ => push.rightRows j)
    have own : Within (u.coords 0) c := by rw [push.rightRows]; exact good
    have ly : Within (u.coords 0) y := by rw [push.rightRows]; exact here
    have caps : ∀ z ∈ ([(.small y c,mark)] : Caps m), G w z.1 z.2 := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact bound
    refine allocate (E := G) (T := T) keep push rfl trivial rfl caps
      (nestedIssueBody (D := D) (σ := τ) held mark inner own ly) ?_
    intro H _ old value
    have movedK := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    have upper : (w.coords (high V)).val ≤ signature m f := by
      rw [push.critical]
      apply w.ordered.monotone
      change min 1 V ≤ T.rank
      exact (Nat.min_le_left 1 V).trans (callable_pos (S := T) trivial)
    have fixP := nestedFix (D := D) (σ := τ) key' good here f upper
    simp only [T,Ty.map,fixP,here.fix (A := A) f (lower push),
      good.fix (A := A) f (lower push)] at movedK
    exact Checked.call rfl rfl (old _ _ _ movedK) (.ret value)

/-- The same three programs as for an outer declaration. Only the
typing of the descriptor changes to use the current decoder. -/
theorem methods (Q : Obj m → Obj m → Prop) (wide : formulaRank D + 5 ≤ V)
    (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Methods A Q s x (nested p q D σ) (payload D ((env A m F).act [a] σ) x) := by
  have atSlot {u : Base m V} (eq : u.coords = s.coords) :
      Handle A p q (formulaRank D) u a ∧ Within (u.coords 0) (nested p q D σ) ∧
        Within (u.coords 0) x := by
    have e := key.keep (t := u) (fs := []) (fun j _ => congrFun eq j)
    exact ⟨e,eq.symm ▸ owner,eq.symm ▸ live⟩
  have fixed := nestedFix key owner live
  refine ⟨?_,?_,?_⟩
  · intro pay E k keep _ caller
    apply implicationHigh (R := 0) (E := E) keep (by simp only [Ty.rank]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low]
    · exact fun u _ _ => projectBody A u _ _
  · intro pay E k keep _ caller
    apply implicationHigh (R := 0) (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq _
      obtain ⟨key',good,_⟩ := atSlot eq
      exact nestedUnpackBody _ key' good
  · intro pay E k keep _ caller
    apply implicationHigh (R := 6) (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq funded
      obtain ⟨key',good,here⟩ := atSlot eq
      exact nestedPackBody funded key' good here

end Q5Bounds.Q5.Lower
