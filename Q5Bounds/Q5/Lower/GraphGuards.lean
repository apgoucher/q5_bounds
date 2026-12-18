import Q5Bounds.Q5.Lower.GraphEntry
import Q5Bounds.Q5.Lower.ReserveLogic

/-! # Closing a finite family of graph laws

The graph and cutoffs are free in the body of the setup sentence.
Every other parameter is supplied at invocation. A chain of guards
recovers edges and smallness from the actual arguments, in order.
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

abbrev Scope (F : Ctx) (V : Nat) := ∀ m, Context (space m F) V

def Claim (C : Scope F V) (a : Form F) (d : Nat) : Prop :=
  ∃ op, ∀ m, Build (fun _ _ => False) (C m) [] (atForm m a) d op

variable {C : Scope F V} {a b : Form F}

theorem Claim.raise (h : Claim C a d) (le : d ≤ e) : Claim C a e := by
  obtain ⟨op,h⟩ := h
  exact ⟨op,fun m x s E xs k l r => h m x s E xs k l (r.shorten le)⟩

theorem Claim.reduce {B : Scope F V} (h : Claim C a d)
    (use : ∀ m x s, (space m F).live x s → (B m).holds x s → (C m).holds x s) :
    Claim B a d := by
  obtain ⟨op,h⟩ := h
  exact ⟨op,fun m x s E xs k l r p => h m x s E xs k l r (use m x s l p)⟩

theorem Claim.both (h : Claim C a d) (k : Claim C b e)
    (le : formulaRank (a.conj b) + 1 ≤ V) :
    Claim C (a.conj b) (cutCost d (cutCost e 0)) := by
  obtain ⟨op,h⟩ := h
  obtain ⟨oq,k⟩ := k
  exact ⟨twoCuts 0 op oq (.shuffle [1,0] 2 (.join (.call 1 [0]))),
    fun m => andI (S := atForm m a) (T := atForm m b) le (h m) (k m)⟩

def tail (m : Nat) (F : Ctx) (i : Kind) : Sub (space m (i::F)) (space m F) :=
  ⟨fun x {_} k => x (.there k), fun _ _ => rfl, fun {_ _ _} h {_} k => h (.there k)⟩

def lift (C : Scope F V) (i : Kind) : Scope (i::F) V :=
  fun m => (C m).reindex (tail m F i)

theorem Claim.all {p : Form (i::F)} (h : Claim (lift C i) p d)
    (le : formulaRank p.abstractFreeTop + 2 ≤ V) :
    Claim C (p.forallFreeTop i) (cutCost 0 d) := by
  obtain ⟨op,h⟩ := h
  refine ⟨.alloc (.shuffle [0] 2 op) (List.range 1) (.call 1 [0]),fun m => ?_⟩
  apply allI (p := p.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := []) (C := C m) le
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  cases old
  exact h m (cons y x) s E [k] keep (extendLive (s := s) (x := x) live good)
    money ctx (.cons (keep.convert caller (.kont (read_abstract tables p (empty m) x y))) .nil)

inductive Gate (F : Ctx) where
  | mark (u c : Raw F)
  | link (g : Cls F) (u v : Raw F)

def Gate.test : Gate F → Form F
  | .mark u c => below u c
  | .link g u v => edge g u v

def Gate.holds (x : Tuple m F) (V : Nat) : Gate F → Prop
  | .mark u c => IsSmallAt V (raw x u) (raw x c)
  | .link g u v => Graph (cls x g) (raw x u) (raw x v)

def assumeGate (C : Scope F V) (a : Gate F) : Scope F V := fun m => {
  permit := fun _ _ => True
  later := fun _ _ _ _ => trivial
  replay := fun _ _ _ _ => trivial
  holds := fun x s => (C m).holds x s ∧ a.holds x V
  keep := by
    intro x s t fs live h rows
    change Tuple m F at x
    refine ⟨(C m).keep live h.1 rows,?_⟩
    have known := h.2
    cases a with
    | mark u c =>
      rw [Gate.holds,raw_move,raw_move]
      exact IsSmallAt.keep (s := s) (t := t) known ((arg m c (valueTerm_all c)).live live)
        fun i _ => rows i (Nat.le_of_lt_succ i.isLt)
    | link g u v =>
      obtain ⟨k,hit,r⟩ := known
      rw [Gate.holds,cls_move,raw_move,raw_move,hit]
      exact ⟨_,rfl,r.keep fs⟩
}

theorem Claim.guard {g : Gate F} (h : Claim (assumeGate C g) a d)
    (wide : formulaRank (g.test.imp a) ≤ V) :
    Claim C (g.test.imp a) (cutCost 0 d) := by
  obtain ⟨op,h⟩ := h
  refine ⟨lambda 0 (.shuffle [] 0 (.shuffle [0] 2 op)),fun m => ?_⟩
  refine arrowContext (Γ := []) (L := d) wide ?_
  intro x s E vs keep live paid ctx frame
  change Tuple m F at x
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,val,remain⟩ := tail.uncons
  cases remain
  suffices a₀ : g.holds x V → Checked tables (fun _ _ => False) E s (.shuffle [0] 2 op) [k,v] by
    cases g with
    | mark u c =>
      change E s ((atForm m (below u c)).run x) v at val
      rw [read_below x u c (valueTerm_all u) (valueTerm_all c)] at val
      exact Checked.reveal (j := 1) rfl val a₀
    | link g u w =>
      refine Checked.consult (p := edge g u w) (β := empty m) (σ := x)
        (j := 1) rfl val (fun known => a₀ ?_)
      exact graphOut (σ := x) (valueTerm_all g) (valueTerm_all u) (valueTerm_all w) known
  intro fact
  exact Checked.shuffle (ys := [k]) rfl
    (h m x s E [k] keep live paid ⟨ctx,fact⟩ (.cons caller .nil))

end Q5Bounds.Q5.Lower.GraphKit
