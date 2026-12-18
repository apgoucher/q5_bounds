import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRows

/-! # A functional two-row table for regularity

The doubleton consists of ordered pairs with keys x,y and outputs α,β.
Since the keys differ, two entries with the same key must select the
same row. The outputs need not be distinct.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Force (N)
open Order.Compose
open Atoms.Equation (openOne makeSet)
variable {α β i j k h R U x' y' : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

structure Table (Γ : List (HF.Formula n)) (x y α β u v R : Fin n) : Prop where
  eq : Order.EqEnv Γ
  different : Pf Γ (N (.eq x y)) 512
  first : Pf Γ (opair x α u) 0
  second : Pf Γ (opair y β v) 0
  both : Pf Γ (doubleton u v R) 0

theorem Table.map (a : Table Γ x y α β u v R) (i : Force.extend f Γ Δ) :
    Table Δ (f x) (f y) (f α) (f β) (f u) (f v) (f R) :=
  ⟨a.eq.map i,carry i a.different,carry i a.first,carry i a.second,carry i a.both⟩

def row (x α i j : Fin n) := andF (.eq x i) (.eq α j)
def choices (x y α β i j : Fin n) := orF (row x α i j) (row y β i j)

theorem tableRow (E : Order.EqEnv Γ) (l : Pf Γ (opair x α u) 0)
    (r : Pf Γ (opair i j k) 24) (h : Pf Γ (.eq k u) 0) :
    Pf Γ (row x α i j) 1048 := by
  obtain ⟨a,b⟩ := Atoms.Equation.comparePairs E (pad l (by decide)) (pad r (by decide)) h
  exact a.andI b (of_decide_eq_true rfl)

theorem Table.read (a : Table Γ x y α β u v R) (h : Pf Γ (entry R i j) 0) :
    Pf Γ (choices x y α β i j) 1132 := by
  let P := andF (opair i.succ j.succ 0) (.mem 0 R.succ)
  have b := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have t := a.map (Order.added P Γ)
  have l := Order.doubletonOut (pad t.both (by decide)) b.opened.right.pf
  let I := HF.Formula.eq 0 u.succ
  let J := HF.Formula.eq 0 v.succ
  let p := row x.succ α.succ i.succ j.succ
  let q := row y.succ β.succ i.succ j.succ
  have s := tableRow (t.eq.push I) (Order.extra I t.first)
    (Order.extra I b.opened.left.pf) (get List.mem_cons_self)
  have r := tableRow (t.eq.push J) (Order.extra J t.second)
    (Order.extra J b.opened.left.pf) (get List.mem_cons_self)
  let Δ := P :: Γ.map (rename Fin.succ)
  have pos : Pf (I :: Δ) (orF p q) 1064 := by
    have no : Pf (N p :: I :: Δ) (N p) 0 := get List.mem_cons_self
    have bad := ap no (Order.extra (N p) s)
    exact (Order.extra (N q) bad).impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have neg : Pf (J :: Δ) (orF p q) 1050 :=
    (Order.extra (N p) r).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have split := Graph.casesOr (Hit.mk l (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) pos neg
  exact b.elim (e:=1084) (done split) (of_decide_eq_true rfl)

private theorem same (E : Order.EqEnv Γ)
    (l : Pf Γ (row x α i j) 0) (r : Pf Γ (row x α i k) 0) :
    Pf Γ (.eq j k) 37 :=
  E.trans (E.symm (l.right (of_decide_eq_true rfl))) (r.right (of_decide_eq_true rfl))

private theorem mixed (E : Order.EqEnv Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (row x α i j) 0) (r : Pf Γ (row y β i k) 0) :
    Pf Γ .bot 513 :=
  ap ne (E.trans (l.left (of_decide_eq_true rfl)) (E.symm (r.left (of_decide_eq_true rfl))))

private theorem choose (E : Order.EqEnv Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (choices x y α β i j) 1132) (r : Pf Γ (choices x y α β i k) 1132) :
    Pf Γ (.eq j k) 1172 := by
  let a := row x α i j
  let b := row y β i j
  let c := row x α i k
  let d := row y β i k
  have ll : Pf (c :: a :: Γ) (.eq j k) 37 :=
    same ((E.push a).push c) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have rr : Pf (d :: b :: Γ) (.eq j k) 37 :=
    same ((E.push b).push d) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have lr : Pf (d :: a :: Γ) .bot 513 :=
    mixed ((E.push a).push d) (Order.extra d (Order.extra a ne))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have rl : Pf (c :: b :: Γ) .bot 513 :=
    mixed ((E.push b).push c) (Order.extra c (Order.extra b ne))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  let q := N (.eq j k)
  have lr' : Pf (d :: a :: Γ) (.eq j k) 523 :=
    (Order.extra q lr).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  have rl' : Pf (c :: b :: Γ) (.eq j k) 523 :=
    (Order.extra q rl).impI.classical.enlarge (of_decide_eq_true rfl) le_rfl
  have right := Hit.mk r (of_decide_eq_true rfl)
  exact Graph.casesOr (Hit.mk l (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (Graph.casesOr (right.under a) (of_decide_eq_true rfl) ll lr')
    (Graph.casesOr (right.under b) (of_decide_eq_true rfl) rl' rr)

theorem Table.func (a : Table Γ x y α β u v R) : Pf Γ (functional R) 1188 := by
  let P := entry R.succ.succ.succ 2 1
  let Q := entry R.succ.succ.succ 2 0
  let Δ := Q :: P :: ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  have p : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have q : Force.extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have r : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) Δ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have t := a.map (comp p (comp q r))
  have l := t.read (i:=2) (j:=1) (get (.tail _ List.mem_cons_self))
  have z := t.read (i:=2) (j:=0) (get List.mem_cons_self)
  have h := choose t.eq t.different l z
  apply h.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,AddSeed.entryDepth,K]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
