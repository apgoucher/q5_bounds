import Q5Bounds.Compiler.Declarations

/-! A nested declaration keeps the original assignment in the owner.
The caller reads that assignment through the live decoder. Rebase the
decoder whenever the assignment moves, including inside a saved body. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Tuple Within rename env)
open MoveEntryReserve (idle save Paid)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt moved)
open MoveLiveNest (nested Handle rename_nested env_rebase vector_first)
open MoveReserve (through rebase)
open MoveFundedCutRows (budget)
open MoveStructuralCutTransport (Program)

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
    {R : Program} {body : Op} (keep : Keeps A E) (wide : (Ty.arr S T).rank ≤ V)
    (paid : Paid A (budget idle R) s) (caller : E s (.kont (.arr S T)) k)
    (fixed : ∀ f, (s.coords (high V)).val ≤ signature m f →
      (Ty.arr S T).map A [f] = .arr S T)
    (inner : ∀ u : Base m V, u.coords = s.coords → Implements A Q u (.arr S T) R body []) :
    Checked A Q E s (.alloc body [] (.call 1 [0])) [k] := by
  let i : Fin (V+1) := ⟨(Ty.arr S T).rank,Nat.lt_succ_of_le wide⟩
  obtain ⟨t,u,f,push⟩ := save paid i
  have upper : (s.coords (high V)).val ≤ signature m f := by
    rw [push.critical]
    apply s.ordered.monotone
    change min 1 V ≤ (Ty.arr S T).rank
    exact (Nat.min_le_left 1 V).trans (callable_pos (S := .arr S T) trivial)
  refine allocate (T := .arr S T) (caps := []) keep push rfl trivial rfl
    (fun _ h => nomatch h) (inner u (funext push.rightRows)) ?_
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

private theorem nestedIssueBody (mark : Cell) (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ)))
      issueProfile issueCode [(.small x (nested p q D σ),mark)] := by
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
    obtain ⟨t,u,f,push⟩ := save paid 0
    refine Checked.packNested (l := 2) rfl field key' good rfl bound push ?_
    intro H _ old token
    have movedK := keep.move (t := t) (fs := [f]) caller (fun j _ => push.leftRows j)
    simp only [Ty.map,here.fix (A := A) f (lower push),good.fix (A := A) f (lower push)] at movedK
    exact Checked.call rfl rfl (old _ _ _ movedK) (.ret token)

private theorem nestedPackBody (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Implements A Q s (.arr (.small x (nested p q D σ))
      (.arr (payload D ((env A m F).act [a] σ) x) (.mem x (nested p q D σ))))
      guardProfile saveGuard [] := by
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
    obtain ⟨t,u,f,push⟩ := save paid i
    have inner := key'.keep (t := u) (fs := []) (fun j _ => push.rightRows j)
    have own : Within (u.coords 0) c := by rw [push.rightRows]; exact good
    have ly : Within (u.coords 0) y := by rw [push.rightRows]; exact here
    have caps : ∀ z ∈ ([(.small y c,mark)] : Caps m), G w z.1 z.2 := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact bound
    refine allocate (E := G) (T := T) keep push rfl trivial rfl caps
      (nestedIssueBody (D := D) (σ := τ) mark inner own ly) ?_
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
theorem nestedLaws (Q : Obj m → Obj m → Prop) (wide : formulaRank D + 5 ≤ V)
    (key : Handle A p q (formulaRank D) s a)
    (owner : Within (s.coords 0) (nested p q D σ)) (live : Within (s.coords 0) x) :
    Laws A Q s x (nested p q D σ) (payload D ((env A m F).act [a] σ) x) := by
  have atSlot {u : Base m V} (eq : u.coords = s.coords) :
      Handle A p q (formulaRank D) u a ∧ Within (u.coords 0) (nested p q D σ) ∧
        Within (u.coords 0) x := by
    have e := key.keep (t := u) (fs := []) (fun j _ => congrFun eq j)
    exact ⟨e,eq.symm ▸ owner,eq.symm ▸ live⟩
  have fixed := nestedFix key owner live
  refine ⟨?_,?_,?_⟩
  · intro E k keep pay caller
    apply implication (E := E) keep (by simp only [Ty.rank]; omega) pay caller
    · intro f hi
      simp only [Ty.map,live.fix (A := A) f hi,owner.fix (A := A) f hi]
    · exact fun u _ => projectBody A u _ _
  · intro E k keep pay caller
    apply implicationHigh (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq
      obtain ⟨key',good,_⟩ := atSlot eq
      exact nestedUnpackBody _ key' good
  · intro E k keep pay caller
    apply implicationHigh (E := E) keep (by simp only [Ty.rank,payload_rank D ((env A m F).act [a] σ) x]; omega) pay caller
    · intro f hi
      have low : (s.coords 0).val ≤ signature m f :=
        Nat.le_trans (s.ordered.monotone (Fin.zero_le _)) hi
      simp only [Ty.map,live.fix (A := A) f low,owner.fix (A := A) f low,fixed f hi]
    · intro u eq
      obtain ⟨key',good,here⟩ := atSlot eq
      exact nestedPackBody key' good here

end LaverWA0.MoveLive

/-! An outer declaration in the open judgment. The old stack and book
travel through the two pushes. The new name, mark and procedure for
each direction of membership are installed in that same frame. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within env rename)
open MoveEntryDecoder (VectorAt moved)
open MoveLiveNest (Strong Handle IsSmallAt guardAt_nested rename_nested env_rebase)
open MoveEntryReserve (Credit)
open MovePullFunding (Base)

local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V : Nat}
    {s : Base m V} {x : Tuple m F} {D : Desc F} {q : VectorAt m V}
    {a : Raw F}

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

private theorem issueAt {d : Nat} (key : Handle tab (q 0) q (formulaRank D) s d)
    (live : Within (s.coords 0) (MoveLiveNest.nested (q 0) q D x)) :
    HoldsAt (cons (MoveLiveNest.nested (q 0) q D x) ((space m F).act [d] x)) s
      (.declaration newest (D.weakenFree Kind.raw)) := by
  refine ⟨⟨q 0,guardAt_nested⟩,?_⟩
  intro wide z good
  have cv := read_lift tab D (cons z (empty m)) ((space m F).act [d] x)
    (MoveLiveNest.nested (q 0) q D x)
  have size := cv.rank
  rw [read_rank,read_rank D (cons z (empty m)) ((space m F).act [d] x)] at size
  have ok : formulaRank D + 5 ≤ V := by rw [← size]; exact wide
  exact (nestedLaws _ ok key live good).convert cv.symm

theorem issueBook {d R : Nat} (ha : valueTerm a = true)
    (key : Strong tab q R s d)
    (owner : Within (s.coords 0) (MoveLiveNest.nested (q 0) q D x))
    (old : BookAt K ((space m F).act [d] x) s)
    (here : (space m F).live ((space m F).act [d] x) s)
    (small : Within (q 0) (raw ((space m F).act [d] x) a))
    (rs : List (BinaryDesc F)) (le : formulaRank D ≤ R)
    (all : ∀ B ∈ rs, formulaRank B ≤ R) :
    BookAt (.outer newest :: declare K a D rs)
      (cons (MoveLiveNest.nested (q 0) q D x) ((space m F).act [d] x)) s := by
  let y := MoveLiveNest.nested (q 0) q D x
  let σ : Tuple m F := (space m F).act [d] x
  have prev := (declarations_lift (K := K) (x := σ) (s := s) y here owner old).1
  intro fs t rows r found
  have same := congrArg (fun z : Tuple m (.raw::F) => HoldsAt z t r) (cons_map tab fs y σ)
  apply same.mpr
  have k := key.keep rows
  rcases List.mem_cons.mp found with rfl | tail
  · change IsCut V (rename tab fs (MoveLiveNest.nested (q 0) q D x)) ∧
      IsOuter V (rename tab fs (MoveLiveNest.nested (q 0) q D x))
    rw [rename_nested]
    exact ⟨⟨_,guardAt_nested⟩,F,moved tab fs q,D,(space m F).act fs x,rfl⟩
  rcases List.mem_cons.mp tail with rfl | tail
  · have fit : Within (t.coords 0) (rename tab fs (MoveLiveNest.nested (q 0) q D x)) :=
      rows.live (X := MoveEntryOwner.obj tab m) (x := y) owner
    rw [rename_nested] at fit
    change HoldsAt (cons (rename tab fs (MoveLiveNest.nested (q 0) q D x))
      ((env tab m F).act fs ((env tab m F).act [d] x))) t
      (.declaration newest (D.weakenFree Kind.raw))
    rw [rename_nested,← env_rebase tab fs d x]
    exact issueAt (x := (space m F).act fs x) (D := D) (k.handle le) fit
  rcases List.mem_cons.mp tail with rfl | tail
  · have before : IsSmallAt V (raw σ a) y := .inr ⟨_,guardAt_nested,small⟩
    have after := before.keep owner (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have e : raw ((space m F).act fs σ) a = rename tab fs (raw σ a) :=
      (arg m a ha).commute fs σ
    change IsSmallAt V
      (raw (cons (rename tab fs y) ((space m F).act fs σ)) (a.weakenFree Kind.raw))
      (rename tab fs y)
    rw [raw_lift ((space m F).act fs σ) (rename tab fs y) a,e]
    exact after
  rcases List.mem_append.mp tail with registered | previous
  · obtain ⟨B,mem,rfl⟩ := List.mem_map.mp registered
    change HoldsAt (cons (rename tab fs (MoveLiveNest.nested (q 0) q D x))
      ((env tab m F).act fs ((env tab m F).act [d] x))) t
      (.registered newest (B.weakenFree Kind.raw))
    rw [rename_nested,← env_rebase tab fs d x]
    let u := MoveLiveNest.nested ((moved tab fs q) 0) (moved tab fs q) D ((space m F).act fs x)
    exact registeredLift u (registeredAt (x := (space m F).act fs x) (D := D)
      (B := B) k (all B mem))
  · exact same.mp (prev fs t rows r previous)

theorem clearLift {j : language.SortSymbol} (t : Expr F j) (ok : valueTerm t = true)
    (k : Kind) : valueTerm (t.weakenFree k) = true := by
  let ρ : Substitution language [] F [] (k::F) :=
    .map VariableSubstitution.boundId (VariableSubstitution.of_renaming (VariableRenaming.weaken k))
  have clear : Clear ρ := ⟨fun _ => rfl, fun _ => rfl⟩
  have e : t.substitute ρ = t.weakenFree k :=
    @FirstOrder.Term.substituteMapped_of_renaming language [] F (k::F) (fun i => .there i) j t
  rw [← e,clear.term,ok]

end LaverWA0.MoveLive.Source

namespace LaverWA0.MoveLive

open MovePullFunding (Base)

variable {m V : Nat}

theorem Frame.cellAt {E : Evidence m V} {s : Base m V} {ts : List (Ty m)} {vs : List Cell}
    {T : Ty m} (frame : Frame E s ts vs) (hit : T ∈ ts) :
    ∃ (j : Nat) (v : Cell), vs[j]? = some v ∧ E s T v := by
  induction frame with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨0,_,rfl,head⟩
    · obtain ⟨j,v,found,value⟩ := ih rest
      exact ⟨j+1,v,found,value⟩

end LaverWA0.MoveLive
