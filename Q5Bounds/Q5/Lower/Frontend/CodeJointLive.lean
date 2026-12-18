import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveCommon
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveAdjoin

/-! # A live name for adjunction

First place g and the tagged pair in the high level M. Bound their
members separately, then apply the two-key consequence of regularity
to put both sets at a single level h below b. Every member of A lies
there. The hereditary proof is independent of these bounds.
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

open private NameChild.atName from Q5Bounds.Q5.Lower.Frontend.CodeNameChild

theorem atBound (a : CheckRank.Frame Γ b M)
    (hb : Pf Γ (.mem h b) 24) (i : Pf Γ (.mem α h) 48) (j : Pf Γ (.mem β h) 48)
    (l : Pf Γ (bounded g α) 24) (r : Pf Γ (bounded t β) 24)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^100+1684) := by
  have s := a.below hb
  have u := fromLower s.ground s.ordinal s.existsLevel (lowerOfBound i l)
  have v := fromLower s.ground s.ordinal s.existsLevel (lowerOfBound j r)
  exact a.into hb (CheckRank.adjoinBound s v u (pad aj (by decide)))

theorem underIndices (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty c) 0) (i : Pf Γ (.mem α b) 24) (j : Pf Γ (.mem β b) 24)
    (l : Pf Γ (bounded g α) 24) (r : Pf Γ (bounded t β) 24)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^123+399) := by
  let P := andF (.mem 0 b.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have h := Hit.mk (boundTwo a pair e i j) (of_decide_eq_true rfl)
  have f := Order.added P Γ
  have left := carry f l
  have right := carry f r
  rw [renBounded] at left right
  have q := atBound (a.map f).high h.opened.left.pf h.opened.right.left.pf
    h.opened.right.right.pf left right (Graph.mapAdjoin f aj)
  exact h.elim (p:=.mem A M) (e:=2^100+1684) (done q) (of_decide_eq_true rfl)

theorem bothRanks (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty c) 0)
    (l : Pf Γ (.mem g M) (2^122)) (r : Pf Γ (.mem t M) (2^122))
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Pf Γ (.mem A M) (2^140) := by
  let P := andF (.mem 0 b.succ) (bounded g.succ 0)
  let Q := andF (.mem 0 b.succ.succ) (bounded t.succ.succ 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := comp i j
  have hl := (a.high.values.character g).left.ap l
  have hr := ((a.map i).high.values.character t.succ).left.ap (carry i r)
  have l' := carry j hl.opened.right.pf
  rw [renBounded] at l'
  have p := underIndices (c:=c.succ.succ) (a.map k) (Graph.carryPair k pair)
    (carry k e) (carry j hl.opened.left.pf) hr.opened.left.pf
    l' hr.opened.right.pf (Graph.mapAdjoin (f:=Fin.succ ∘ Fin.succ) k aj)
  have step := hr.elim (p:=.mem A.succ M.succ) (e:=2^123+399)
    (done p) (of_decide_eq_true rfl)
  refine pad (d:=2^123+495) (hl.elim (p:=.mem A M) (e:=2^123+447)
    ?_ (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact done (pad step (by decide))

theorem toHigh (a : FamilySite.Data Γ w W κ L b M) (l : Pf Γ (named w g) 512) :
    Pf Γ (.mem g M) (2^100+133) :=
  memOfIn (a.high.ground.uniformAt (ordOfReg a.high.reg)) a.high.lev
    ((NameChild.atName a.names g).left.ap l).left.pf

theorem adjoin (a : FamilySite.Data Γ w W κ L b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (lg : Pf Γ (named w g) 512)
    (lp : Pf Γ (named w p) 512) (e : Pf Γ (empty c) 0)
    (o : Pf Γ (opair p c t) 0) (aj : Pf Γ (Graph.adjoin g t A) 0) :
    Pf Γ (named w A) (2^142) := by
  have l := toHigh a lg
  have p' := toHigh a lp
  have j := CheckRank.tagIn a.high.ground (pad a.high.reg (by decide))
    (pad a.high.lev (by decide)) p' (pad (Graph.tagIntro e o) (by decide))
  have rank := bothRanks a pair e (pad l (by decide)) (pad j (by decide)) aj
  exact ofRows a pair unions (adjoinRows a lg lp e o aj) rank

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
