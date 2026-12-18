import Q5Bounds.Compiler.Readback
import Q5Bounds.Tables.Canonical

/-! Assignments have two support bounds. The evaluator supplies the
whole world, so a class argument and a raw argument can use different
rows even when they occur in the same captured tuple. -/
namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open MoveEntryOwner (Tuple Value env)
open MoveEntryPort (Rows routed)
open MovePullFunding (Base)

structure Space (A : BinaryFamily) (m : Nat) where
  carrier : Type
  act : List Nat → carrier → carrier
  nil : ∀ x, act [] x = x
  append : ∀ gs fs x, act (gs ++ fs) x = act gs (act fs x)
  live : {V : Nat} → carrier → Base m V → Prop
  keep : ∀ {V : Nat} {x : carrier} {s t : Base m V} {fs}, live x s →
    Rows A fs s t V → live (act fs x) t
  fix : ∀ {V : Nat} {x : carrier} {s : Base m V}, live x s → ∀ a,
    (s.coords (high V)).val ≤ signature m a → act [a] x = x

def tupleSpace (A : BinaryFamily) (m : Nat) (F : Ctx) : Space A m where
  carrier := Tuple m F
  act := (env A m F).act
  nil := (env A m F).nil
  append := (env A m F).append
  live x s := ∀ {i} (j : Variable F i), Live s (x j)
  keep h rows := fun j => Live.keep (h j) rows
  fix h a hi := by funext i j; exact Live.fix (A := A) (h j) a hi

def valueSpace (A : BinaryFamily) (m : Nat) (i : Kind) : Space A m where
  carrier := Value m i
  act := (MoveEntryOwner.sort A m i).act
  nil := (MoveEntryOwner.sort A m i).nil
  append := (MoveEntryOwner.sort A m i).append
  live x s := Live s x
  keep h rows := Live.keep h rows
  fix h a hi := Live.fix (A := A) h a hi

variable {A : BinaryFamily} {m V : Nat} {X Y : Space A m}

def Space.prod (X Y : Space A m) : Space A m where
  carrier := X.carrier × Y.carrier
  act fs p := (X.act fs p.1,Y.act fs p.2)
  nil p := Prod.ext (X.nil p.1) (Y.nil p.2)
  append gs fs p := Prod.ext (X.append gs fs p.1) (Y.append gs fs p.2)
  live p s := X.live p.1 s ∧ Y.live p.2 s
  keep h rows := ⟨X.keep h.1 rows,Y.keep h.2 rows⟩
  fix h a hi := Prod.ext (X.fix h.1 a hi) (Y.fix h.2 a hi)

structure Sub (X Y : Space A m) where
  run : X.carrier → Y.carrier
  commute : ∀ fs x, run (X.act fs x) = Y.act fs (run x)
  live : ∀ {V : Nat} {x : X.carrier} {s : Base m V}, X.live x s → Y.live (run x) s

def Sub.fst (X Y : Space A m) : Sub (X.prod Y) X :=
  ⟨fun z => z.1,fun _ _ => rfl,fun h => h.1⟩

def Sub.extend (a : Sub X Y) : Sub X (X.prod Y) :=
  ⟨fun x => (x,a.run x),fun fs x => Prod.ext rfl (a.commute fs x),fun h => ⟨h,a.live h⟩⟩

structure Context (X : Space A m) (V : Nat) where
  permit : X.carrier → List Nat → Prop
  later : ∀ x fs gs, permit x fs → permit (X.act gs x) (gs ++ fs)
  replay : ∀ x fs ts, permit x fs → permit (X.act (routed A m fs ts) x) fs
  holds : X.carrier → Base m V → Prop
  keep : ∀ {x s t fs}, X.live x s → holds x s →
    Rows A fs s t V → holds (X.act fs x) t

def Context.empty : Context X V :=
  ⟨fun _ _ => True,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,
    fun _ _ => True,fun _ _ _ => trivial⟩

def Context.reindex (C : Context Y V) (a : Sub X Y) : Context X V where
  permit x := C.permit (a.run x)
  later x fs gs h := by rw [a.commute]; exact C.later _ _ _ h
  replay x fs ts h := by rw [a.commute]; exact C.replay _ _ _ h
  holds x s := C.holds (a.run x) s
  keep ok c rows := by rw [a.commute]; exact C.keep (a.live ok) c rows

/-- A signature indexed by the current assignment. -/
structure Family (X : Space A m) where
  run : X.carrier → Ty m
  rank : Nat
  height : ∀ x, (run x).rank = rank
  act : ∀ fs x, (run x).map A fs = run (X.act fs x)

variable {Γ : List (Family X)} {S T : Family X}

def Family.kont (S : Family X) : Family X :=
  ⟨fun x => .kont (S.run x), S.rank+1,fun x => by simp [Ty.rank,S.height],
    fun fs x => congrArg Ty.kont (S.act fs x)⟩

def Family.arr (S T : Family X) : Family X :=
  ⟨fun x => .arr (S.run x) (T.run x), max S.rank (T.rank+1)+1,
    fun x => by simp [Ty.rank,S.height,T.height],
    fun fs x => congrArg₂ Ty.arr (S.act fs x) (T.act fs x)⟩

def Family.pair (S T : Family X) : Family X :=
  ⟨fun x => .pair (S.run x) (T.run x), max S.rank T.rank,
    fun x => by simp [Ty.rank,S.height,T.height],
    fun fs x => congrArg₂ Ty.pair (S.act fs x) (T.act fs x)⟩

def types (x : X.carrier) (Γ : List (Family X)) := Γ.map fun z => z.run x

theorem types_act (x : X.carrier) (Γ : List (Family X)) (fs : List Nat) :
    (types x Γ).map (Ty.map A fs) = types (X.act fs x) Γ := by
  simp [types,List.map_map,Function.comp_def,Family.act]

def bindCode (n : Nat) (p d : Op) := Op.alloc d (List.range n) p
def skip (p : Op) := Op.shuffle [0] 2 p

def lambda (n : Nat) (p : Op) :=
  Op.alloc (.shuffle [1,0] 3 p) (List.range (n+1)) (.call 1 [0])

def twoCuts (n : Nat) (p d tail : Op) :=
  bindCode (n+1) (skip p) (bindCode (n+2) (skip (skip d)) tail)

private def applyCode (n : Nat) (p d : Op) := twoCuts n p d (.call 1 [0,2])
private def pairCode (n : Nat) (p d : Op) :=
  twoCuts n p d (.shuffle [1,0] 2 (.join (.call 1 [0])))

def guardedCode (n : Nat) (l r p : Op) : Op :=
  let arg := Op.call 0 [1]
  let forward := pairCode (n+1) (applyCode (n+1) (skip l) arg) (applyCode (n+1) (skip r) arg)
  let part (j : Nat) := bindCode (n+2) (skip arg) (.fields (.call 2 [j]))
  let reverse := applyCode (n+1) (applyCode (n+1) (skip p) (part 0)) (part 1)
  pairCode n (lambda n forward) (lambda n reverse)

def lawCode (n : Nat) : Op :=
  let adapt (d : Op) := Op.shuffle [0] (n+1) (give d)
  guardedCode n (adapt project) (adapt (.unpack 0 1)) (adapt saveGuard)

end LaverWA0.MoveLive

namespace LaverWA0.MoveLive

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple)

variable {A : BinaryFamily} {m V : Nat} {X Y : Space A m}
    {B F : Ctx} {Γ : List (Family X)}

def Family.reindex (S : Family X) (f : Sub Y X) : Family Y :=
  ⟨fun y => S.run (f.run y),S.rank,fun _ => S.height _,fun fs y => by
    rw [f.commute,S.act]⟩

theorem types_reindex (Γ : List (Family X)) (f : Sub Y X) (y : Y.carrier) :
    types y (Γ.map fun z => z.reindex f) = types (f.run y) Γ := by
  simp [types,Function.comp_def,Family.reindex]

def Family.all (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family X :=
  ⟨fun x => .all i p (β.run x) (σ.run x),formulaRank p + 2,fun _ => rfl,fun fs x => by
    rw [Ty.map,β.commute,σ.commute]
    rfl⟩

def Family.someValue (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family X :=
  ⟨fun x => .someValue i p (β.run x) (σ.run x),max (sortRank i) (formulaRank p),fun _ => rfl,fun fs x => by
    rw [Ty.map,β.commute,σ.commute]
    rfl⟩

def Family.bound (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) : Family (X.prod (valueSpace A m i)) :=
  ⟨fun z => read p (cons z.2 (β.run z.1)) (σ.run z.1),formulaRank p,fun _ => read_rank ..,
    fun fs z => by
      refine (read_map A fs p (cons z.2 (β.run z.1)) (σ.run z.1)).trans ?_
      apply congrArg₂ (fun (b : Tuple m (i::B)) (f : Tuple m F) => read p b f)
      · refine (cons_map A fs z.2 (β.run z.1)).trans ?_
        exact congrArg (@cons m B i (MoveEntryOwner.rename A fs z.2))
          (β.commute fs z.1).symm
      · exact (σ.commute fs z.1).symm⟩

def Family.instanceAt (i : Kind) (p : Formula language (i::B) F)
    (β : Sub X (tupleSpace A m B)) (σ : Sub X (tupleSpace A m F)) (a : Sub X (valueSpace A m i)) : Family X :=
  (Family.bound i p β σ).reindex a.extend

end LaverWA0.MoveLive

namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)

abbrev space (m : Nat) (F : Ctx) := tupleSpace Q5Bounds.tables m F

structure Meaning where
  context : ∀ {F : Ctx}, Book F → ∀ m V, Context (space m F) V
  emptyBook : ∀ m V, context (F := []) [] m V = Context.empty

variable {F : Ctx}

def atForm (m : Nat) (p : Form F) : Family (space m F) where
  run x := read p (empty m) x
  rank := formulaRank p
  height x := read_rank ..
  act fs x := by
    refine (read_map Q5Bounds.tables fs p (empty m) x).trans ?_
    have same : Eq (α := Tuple m []) ((space m []).act fs (empty m)) (empty m) := by
      funext _ j; cases j
    exact congrArg (fun t : Tuple m [] => read p t ((space m F).act fs x)) same

abbrev stack (m : Nat) (Γ : Assumptions F) := Γ.map (atForm m)

end LaverWA0.MoveLive.Source
