import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveTable

/-! # Using regularity for a common bound on two indices

Use the last conjunct of regularity at κ ∈ b. The keys are given as
members of the κ level, so they belong to the level supplied by that
conjunct irrespective of the choice of witness. Reading both rows of
the table at the same bound proves α,β ∈ h ∈ b.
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

open GraphKit.Orders (regular regularF boundF)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def bound (R U b : Fin n) := rename (three R U b) boundF
def test (U b : Fin n) := HF.Formula.all ((functional 0).imp (bound 0 U.succ b.succ))
def request (κ b : Fin n) := ex (andF (level κ.succ 0) (test 0 b.succ))
def common (α β b : Fin n) :=
  ex (andF (.mem 0 b.succ) (andF (.mem α.succ 0) (.mem β.succ 0)))

theorem requestOf (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24) :
    Hit Γ (request κ b) 99 := by
  have r := Hit.mk a.reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot κ
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  exact p.ap lt

theorem tableBound (t : Table Γ x y α β u v R) (s : Hit Γ (test U b) 24) :
    Hit Γ (bound R U b) 1189 := by
  have q := s.atSlot R
  rw [rename,bound,Line.rename_comp,SetArithmetic.three_map] at q
  exact q.ap t.func

def clause (R U b h : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 U.succ.succ)
    (.imp (.mem 0 b.succ.succ) (.imp (entry R.succ.succ 1 0) (.mem 0 h.succ.succ)))))

theorem atEntry (s : Hit Γ (clause R U b h) 24)
    (i : Pf Γ (.mem x U) (2^123)) (j : Pf Γ (.mem α b) 24)
    (e : Pf Γ (entry R x α) 116) : Pf Γ (.mem α h) (2^123+3) := by
  have q := ((s.atSlot x).atSlot α).ap i
  exact ((q.ap j).ap e).pf

theorem Table.common (t : Table Γ x y α β u v R) (s : Hit Γ (test U b) 24)
    (l : Pf Γ (.mem x U) (2^123)) (r : Pf Γ (.mem y U) (2^123))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (Live.common α β b) (2^123+111) := by
  have a : Hit Γ (ex (andF (.mem 0 b.succ) (clause R.succ U.succ b.succ 0))) 1189 :=
    tableBound t s
  let P := andF (.mem 0 b.succ) (clause R.succ U.succ b.succ 0)
  have k := Order.added P Γ
  have tl := Graph.entryIntro t.first (t.eq.leftMem (pad t.both (by decide)))
  have tr := Graph.entryIntro t.second (t.eq.rightMem (pad t.both (by decide)))
  have p := atEntry (x:=x.succ) (α:=α.succ) a.opened.right
    (carry k l) (carry k i) (carry k tl)
  have q := atEntry (x:=y.succ) (α:=β.succ) a.opened.right
    (carry k r) (carry k j) (carry k tr)
  have e := a.opened.left.pf.andI (p.andI q (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  refine a.elim (p:=Live.common α β b) (e:=2^123+63) ?_ (of_decide_eq_true rfl)
  change Goal _ (Live.common α.succ β.succ b.succ) _
  apply Goal.witness (P:=andF (.mem 0 b.succ.succ) (andF (.mem α.succ.succ 0)
    (.mem β.succ.succ 0))) 0
  exact done e

theorem Table.boundBoth (t : Table Γ x y α β u v R)
    (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24)
    (l : Pf Γ (inLevelF x κ) (2^122)) (r : Pf Γ (inLevelF y κ) (2^122))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (Live.common α β b) (2^123+159) := by
  have req := requestOf a lt
  let P := andF (level κ.succ 0) (test 0 b.succ)
  have k := Order.added P Γ
  have un := ((a.below lt).map k).unif
  have left := memOfIn un req.opened.left.pf (Rank.carryIn k l)
  have right := memOfIn un req.opened.left.pf (Rank.carryIn k r)
  have c := (t.map k).common req.opened.right (pad left (by decide)) (pad right (by decide))
    (carry k i) (carry k j)
  exact req.elim (p:=Live.common α β b) (e:=2^123+111) (done c) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
