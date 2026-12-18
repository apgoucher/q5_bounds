import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPure
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseStep

/-! # The low diagonal is a simultaneous coinduction witness for both graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Order.Compose (Hit Goal done)
open Decide
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

variable {L D : Fin n}

/-- Separate the diagonal from M. The only parameter is the low level L. -/
def predicate : HF.Formula 2 := ex (andF (.mem 0 2) (ordered 0 0 1))

theorem size : depth predicate ≤ 25 := by decide

def law (D M L : Fin n) := defines predicate (Fin.elim0 : Fin 0 → Fin n) M L D

theorem mapLaw (i : Force.extend f Γ Δ) (h : Pf Γ (law D M L) 0) :
    Pf Δ (law (f D) (f M) (f L)) 0 := by
  have a := carry i h
  rw [law,renDefines] at a
  have eq : f ∘ (Fin.elim0 : Fin 0 → Fin n) = (Fin.elim0 : Fin 0 → Fin m) :=
    funext fun t => Fin.elim0 t
  rw [eq] at a
  exact a

def SelfMatch (Γ : List (HF.Formula n)) (t : Target) (D T L : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x v, Pf Δ (.mem x (f L)) 24 → Pf Δ (.mem v x) 0 →
      Pf Δ (member t (f D) (f T) v v) (2^223)

theorem SelfMatch.map (s : SelfMatch Γ t D T L) (i : Force.extend f Γ Δ) :
    SelfMatch Δ t (f D) (f T) (f L) := fun j => s (comp i j)

theorem both (s : SelfMatch Γ t D T L) (l : Pf Γ (.mem x L) 24) :
    Pf Γ (covers t D T x x) (2^223+108) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have h := s i x.succ 0 (carry i l) (get List.mem_cons_self)
  have a : Goal Γ (covers t D T x x) (2^223+108) := by
    unfold covers
    refine Goal.leftRight (d:=2^223+84) (e:=2^223+84) ?_ ?_
    all_goals
      apply Goal.all
      apply Goal.imp
      apply Goal.witness 0
      simp only [Line.rename_and,rename,renMember]
      have a : Pf (.mem 0 x.succ :: Γ.map (rename Fin.succ)) (.mem 0 x.succ) 0 :=
        get List.mem_cons_self
      exact ((done a).leftRight (done h)).raise (by decide)
  exact a ((depCovers ..).trans (by decide))

theorem atCodeOf (h : Pf Γ (law D M L) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z D) (andF (.mem z M)
      (ex (andF (.mem 0 L.succ) (ordered 0 0 z.succ))))) 2 :=
  ⟨atPoint (size.trans (by decide)) h z,of_decide_eq_true rfl⟩

private theorem endPoint (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (l : Pf Γ (.mem x L) 24) (o : Pf Γ (ordered x x z) 24) :
    Goal Γ (admits t D M T z) (2^223+240) := by
  have m := ap (subAt low x) l
  unfold admits
  apply Goal.witness x
  rw [Line.rename_ex]
  apply Goal.witness x
  rw [renEnds,renEnds]
  exact ((done o).leftRight ((done m).leftRight ((done m).leftRight (done (both s l))))).raise
    (by decide)

theorem shiftAdmits (f : Fin n → Fin m) :
    rename f (admits t D M T z) = admits t (f D) (f M) (f T) (f z) := by
  unfold admits
  rw [Line.rename_ex,Line.rename_ex,renEnds]
  rfl

theorem admitsDiag (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (j : Pf Γ (.mem z D) 0) :
    Goal Γ (andF (.mem z M) (admits t D M T z)) (2^223+312) := by
  have a := (atCodeOf h z).left.ap j
  have v : Goal Γ (admits t D M T z) (2^223+288) := by
    refine (a.right.elim (p:=admits t D M T z) (e:=2^223+240) ?_).raise (by decide)
    have i := Order.added (andF (.mem 0 L.succ) (ordered 0 0 z.succ)) Γ
    rw [shiftAdmits]
    have k := carry i low
    rw [renSub] at k
    exact endPoint (x:=0) (z:=z.succ) (s.map i) k a.right.opened.left.pf a.right.opened.right.pf
  exact ((done a.left.pf).leftRight v).raise (by decide)

theorem contained (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (g : Pf Γ (graph t G M T) 0) :
    Pf Γ (sub D G) (2^223+319) := by
  refine pad (coinduct (P:=operator t) (σ:=two M T) (M:=M) (G:=D) (J:=G)
    (d:=0) (e:=2^223+318) (small t) g ?_) (by decide)
  have r : depth (post (operator t) (two M T) M D) ≤ 430 := by
    have l : depth (operator t) + 5 ≤ 430 := by
      have v := depEnds t (3 : Fin 6) 4 5 2 1 0
      unfold operator admits
      rw [depth_ex,depth_ex]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right v _) _) _) (by decide)
    rw [depPost]; exact l
  suffices a : Goal Γ (post (operator t) (two M T) M D) (2^223+318) from a r
  unfold post
  apply Goal.all
  apply Goal.imp
  have i := Order.added (.mem 0 D.succ) Γ
  have k := carry i low
  rw [renSub] at k
  have w : lift (two M T) = two M.succ T.succ := SetArithmetic.two_map Fin.succ M T
  rw [w]
  rw [atSlots]
  exact admitsDiag (s.map i) (L:=L.succ) k (mapLaw i h) (get List.mem_cons_self)

/-- Every code of a low diagonal pair belongs to the separated set D,
provided ordered pairs are closed in the high level. -/
theorem codeMem (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0)
    (l : Pf Γ (.mem x L) 0) (o : Pf Γ (ordered x x z) 0) :
    Pf Γ (.mem z D) 13275 := by
  have m := pad (ap (subAt low x) l) (show _ ≤ 13248 by decide)
  have p := Reverse.pairClosureAt pair o m m
  have q : Goal Γ (ex (andF (.mem 0 L.succ) (ordered 0 0 z.succ))) 36 := by
    apply Goal.witness x
    rw [Line.rename_and,Graph.orderedEq]
    exact (done l).leftRight (done o)
  exact ((atCodeOf h z).right.ap ((done p).leftRight q (of_decide_eq_true rfl))).pf

theorem fixedEntry (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (subgraph : Pf Γ (sub D G) (2^223+319)) (l : Pf Γ (.mem x L) 0) :
    Pf Γ (entry G x x) (2^223+406) := by
  refine openAt (Q:=entry G x x) (e:=2^223+358) (Order.makePairs pairs x x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ i o
  have lo := carry i low
  have su := carry i subgraph
  rw [renSub] at lo su
  have k := codeMem (x:=x.succ) (z:=0) (mapLaw i h) lo (carry i pair) (carry i l) o
  rw [Graph.entryEq]
  exact Graph.entryIntro o (ap (subAt su 0) k)

/-- The same local check implies the literal fixedness sentence for
either action, including raw sets which fail the row or pair test. -/
theorem fixed (s : SelfMatch Γ t D T L) (low : Pf Γ (sub L M) 0)
    (h : Pf Γ (law D M L) 0) (g : Pf Γ (graph t G M T) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ) :
    Pf Γ (fixes G L) (2^223+412) := by
  have i := Order.added (.mem 0 L.succ) Γ
  have lo := carry i low
  have su := carry i (contained s low h g)
  rw [renSub] at lo su
  have q := fixedEntry (x:=0) (mapLaw i h) lo (carry i pair) (Graph.carryPair i pairs) su
    (get List.mem_cons_self)
  exact (done q).imp.all (of_decide_eq_true rfl)

theorem fixedSize (F H L : Fin n) : depth (andF (fixes F L) (fixes H L)) ≤ 100 := by
  simp only [depth_and,fixes,depth,entryDepth]; decide

/-- A single Separation suffices for the two actions. The name check
may use the resulting fixedness of the condition graph at height zero. -/
theorem joint {F H S : Fin n}
    (sep : Order.closed n (PathSeparate.sepF predicate) ∈ Γ)
    (low : Pf Γ (sub L M) 0) (pair : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (rows : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      SelfMatch Δ .condition D (f S) (f L))
    (tags : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ D, Pf Δ (law D (f M) (f L)) 0 →
      Pf Δ (fixes (f F) (f L)) 0 → SelfMatch Δ .name D (f F) (f L)) :
    Pf Γ (andF (fixes F L) (fixes H L)) (2^223+487) := by
  have a := separate (k:=0) (P:=predicate) (by decide)
    (size.trans (by decide)) sep Fin.elim0 M L
  refine openAt (Q:=andF (fixes F L) (fixes H L)) (e:=2^223+439) a ?_ ((fixedSize ..).trans (by decide)) ?_
  · rw [depDefines]
    have := size
    omega
  intro Θ i o
  have eq : lift (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [eq] at o
  have k := carry i low
  rw [renSub] at k
  have j := Force.addContext Θ (fixes F.succ L.succ)
  have r := fixed (rows i 0 o) k o (carryGraph i c) (carry i pair) (Graph.carryPair i pairs)
  have v := comp i j
  have l := carry v low
  rw [renSub] at l
  have g := mapLaw j o
  have u := fixed (tags v 0 g (get List.mem_cons_self)) l g
    (carryGraph v h) (carry v pair) (Graph.carryPair v pairs)
  rw [Line.rename_and]
  change Pf Θ (andF (fixes F.succ L.succ) (fixes H.succ L.succ)) _
  have vh := cite (Q:=fixes H.succ L.succ) r (of_decide_eq_true rfl) (of_decide_eq_true rfl) u
  exact (done r).leftRight (done vh) ((fixedSize ..).trans (by decide))

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
