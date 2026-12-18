import Q5Bounds.Q5.Lower.Frontend.CodeCheckRank
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphBound
import Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteData

/-! # Rank bounds for the graph and the check of the number set

If W ∈ κ then x ∈ W implies x ∈ κ by transitivity, and hence x ∈ L.
Choose an intermediate r with κ ∈ r ∈ t. A pair of two members of L
therefore belongs to M. For the family itself, every subset of L has
all its elements in the level at κ. Thus κ witnesses the bound at t.
Neither argument uses the description of W as the set of numbers. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

variable {M W U p : Fin n}

theorem Frame.layer (a : Frame Γ κ L) : Rank.Layer Γ κ := by
  have s : depth (ex (level κ.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have u := levelDepth κ.succ 0
    omega
  have v : Pf Γ (ex (level κ.succ 0)) 36 := by
    refine Deriv.exI L ?_ (fits s)
    rw [renLevel]
    exact a.lev
  exact ⟨a.ground,pad (ordOfReg a.reg) (by decide),pad v (by decide),s⟩

theorem memberIn (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (i : Pf Γ (.mem y L) e) : Pf Γ (.mem y M) (max (max d e) (2^120)+1280) := by
  have h := lowerOfIn a.layer.unif (inOfMem a.lev i)
  have g := liftBound (ordOfReg b.reg) j h
  exact pad (ap (b.values.character y).right.pf g) (by omega)

theorem subsetIn (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (s : Pf Γ (sub U L) e) : Pf Γ (.mem U M) (max (max d e) (2^120)+1280) := by
  let q := HF.Formula.mem 0 U.succ
  have h := carry (added q Γ) a.lev
  rw [renLevel] at h
  have z : Hit Γ (sub U L) e := ⟨s,of_decide_eq_true rfl⟩
  have low := inOfMem h z.fresh.start.pf
  have r := (done low).imp.all (small (boundedDepth U κ))
  exact pad (ap (b.values.character U).right.pf (lowerOfBound j r)) (by omega)

private theorem pairAt (a : Frame Γ κ L) (b : Frame Γ t M)
    (j : Pf Γ (.mem κ t) 24) (i : Pf Γ (.mem W κ) 24)
    (m : Pf Γ (.mem x W) 0) (l : Pf Γ (.mem y L) 0) (u : Pf Γ (ordered x y p) 0) :
    Pf Γ (.mem p M) (2^120+48) := by
  have st := b.limit j
  let P := andF (.mem κ.succ 0) (.mem 0 t.succ)
  have f := added P Γ
  have low := a.layer
  have mid := (b.map f).below st.opened.right.pf
  have hi := b.layer.map f
  have x' := low.contains (trans (ordOfReg a.reg) i m)
  have y' := inOfMem a.lev l
  have k := carry f u
  rw [Graph.orderedEq] at k
  have h := Rank.pairRank (low.map f) mid hi st.opened.left.pf st.opened.right.pf
    (Hit.mk (pad k (by decide)) ((Graph.ordDepth ..).trans (by decide)))
    (Rank.carryIn f x') (pad (Rank.carryIn f y') (by decide))
  have out := memOfIn hi.unif (b.map f).lev h
  refine st.elim (p:=HF.Formula.mem p M) (e:=2^120) ?_ (of_decide_eq_true rfl)
  exact (done out).raise (by decide)

theorem pairBound (a : Frame Γ κ L) (b : Frame Γ t M) (j : Pf Γ (.mem κ t) d)
    (i : Pf Γ (.mem W κ) d) (h : d ≤ 2^219) : FamilyGraph.PairBound Γ M W L := by
  intro m Δ f ext x y p mx my ord
  let D := HF.Formula.mem (f W) (f κ) :: HF.Formula.mem (f κ) (f t) :: Δ
  have k : Force.extend id Δ D := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h' := pairAt (a.map (comp ext k)) (b.map (comp ext k))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra _ (extra _ mx)) (extra _ (extra _ my)) (extra _ (extra _ ord))
  have j' : Pf Δ (.mem (f κ) (f t)) d := carry ext j
  have i' : Pf Δ (.mem (f W) (f κ)) d := carry ext i
  apply ((h'.impI.impI.mp j').mp i').enlarge (of_decide_eq_true rfl)
  omega

theorem atFamily {w : Force.Site n} (a : FamilySite.Data Γ w W κ L t M) :
    FamilyGraph.PairBound Γ M W L :=
  pairBound a.low a.high a.rise a.small (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
