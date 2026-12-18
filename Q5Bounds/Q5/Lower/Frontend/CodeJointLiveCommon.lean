import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular

/-! # Constructing the finite witness for regularity

Use the given empty set and its ordered pair with itself for the two
keys. Both are in the lower level by tag closure. The outer doubleton
of the ordered pair has a member, so the keys are distinct.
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

theorem twoKeys (a : CheckRank.Frame Γ b M) (lt : Pf Γ (.mem κ b) 24)
    (pair : Order.pairLaw n ∈ Γ) (ne : Pf Γ (N (.eq x y)) 512)
    (l : Pf Γ (inLevelF x κ) (2^122)) (r : Pf Γ (inLevelF y κ) (2^122))
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (common α β b) (2^123+303) := by
  refine openOne (q:=common α β b) (e:=2^123+255) (Order.makePairs pair x α)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ s u
  refine openOne (q:=common α.succ β.succ b.succ) (e:=2^123+207)
    (Order.makePairs (Graph.carryPair s pair) y.succ β.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Λ t v
  refine openOne (q:=common α.succ.succ β.succ.succ b.succ.succ) (e:=2^123+159)
    (makeSet (Graph.carryPair (comp s t) pair) 1 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ z R
  let f := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have k := comp s (comp t z)
  have table : Table Θ (f x) (f y) (f α) (f β) 2 1 0 :=
    ⟨a.ground.equality.map k,carry k ne,carry (comp t z) u,carry z v,R⟩
  exact table.boundBoth (κ:=f κ) (a.map k) (carry k lt) (Rank.carryIn k l) (Rank.carryIn k r)
    (carry k i) (carry k j)

private theorem distinct (E : Order.EqEnv Γ) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (opair c c y) 0) : Pf Γ (N (.eq c y)) 512 := by
  let P := andF (doubleton c.succ.succ c.succ.succ 1)
    (andF (doubleton c.succ.succ c.succ.succ 0) (doubleton 1 0 y.succ.succ))
  have p : Hit Γ (ex (ex P)) 0 := ⟨o,of_decide_eq_true rfl⟩
  have k := comp (Order.added (ex P) Γ) (Order.added P _)
  have m := (E.map k).leftMem p.opened.opened.right.right.pf
  let q := HF.Formula.eq c.succ.succ y.succ.succ
  have z : Pf _ (empty c.succ.succ) 0 := carry k e
  have no : Pf _ (N (.mem 1 c.succ.succ)) 2 :=
    (z.allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (Order.extra q no)
    (((E.map k).push q).back (get List.mem_cons_self) (Order.extra q m))
  have h := bad.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl : price (N q) ≤ K)) le_rfl
  apply pad (d:=180) _ (by decide)
  exact p.elim (p:=N (.eq c y)) (e:=132)
    (p.opened.elim (p:=N (.eq c.succ y.succ)) (e:=84) (done h)) (of_decide_eq_true rfl)

theorem boundTwo (a : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty c) 0)
    (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24) :
    Pf Γ (common α β b) (2^123+351) := by
  refine openOne (q:=common α β b) (e:=2^123+303) (Order.makePairs pair c c)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f o
  have k := a.map f
  have l := k.low
  have z : Pf Δ (empty c.succ) 0 := carry f e
  have rr := CheckRank.emptyIn l.ground l.reg l.lev (pad z (by decide))
  have tt := Graph.tagIntro (y:=c.succ) (t:=0) z o
  have r := CheckRank.tagIn l.ground (pad l.reg (by decide)) (pad l.lev (by decide))
    rr (pad tt (by decide))
  exact twoKeys k.high k.rise (Graph.carryPair f pair)
    (distinct (y:=0) l.ground.equality z o)
    (pad (inOfMem l.lev rr) (by decide)) (pad (inOfMem l.lev r) (by decide))
    (carry f i) (carry f j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
