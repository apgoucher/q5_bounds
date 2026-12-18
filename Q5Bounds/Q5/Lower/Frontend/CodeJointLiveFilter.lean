import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSpec

/-! # Hereditary liveness of a filtered name

A bound on the members of L also bounds the members of each subset h.
Read the containment directly from the filter. Cut the rank witness at
the end so it may have arbitrary height independently of the clean proof.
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

open Order.Compose
variable {U h : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

theorem filterSubset (s : depth P ≤ 9000) (u : Pf Γ (Filter.spec P w L A ρ h) 0) :
    Pf Γ (sub h L) 57 := by
  let D := HF.Formula.mem 0 h.succ
  have i := Order.added D Γ
  have j := carry i u
  rw [Filter.renSpec] at j
  have a := (Filter.read (j:=0) s j (get (d:=0) List.mem_cons_self)).1
  exact (done a).imp.all (of_decide_eq_true rfl)

theorem subBound (l : Pf Γ (bounded L b) 24) (s : Pf Γ (sub h L) 57) :
    Pf Γ (bounded h b) 67 := by
  let D := HF.Formula.mem 0 h.succ
  let Δ := D :: Γ.map (rename Fin.succ)
  have a := Hit.mk l (small (boundedDepth ..))
  have t := Hit.mk s (of_decide_eq_true rfl)
  have m : Pf Δ (.mem 0 L.succ) 60 := t.fresh.start.pf
  have q := (a.fresh.under D).ap m
  exact (done q.pf).imp.all (small (boundedDepth ..))

theorem subsetRank (a : CheckRank.Frame Γ b M) (rank : Pf Γ (.mem L M) 24)
    (subH : Pf Γ (sub h L) 57) : Pf Γ (.mem h M) (2^140) := by
  let D := andF (.mem 0 b.succ) (bounded L.succ 0)
  have i := Order.added D Γ
  have j := a.bound rank
  have k := subBound j.opened.right.pf (Graph.carrySub i subH)
  have m := (a.map i).into j.opened.left.pf k
  refine pad (j.elim (p:=.mem h M) (e:=2^100+128) ?_ (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact done (pad m (by decide))

theorem ofFilter (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h) (rank : Pf Γ (.mem L M) d) :
    Pf Γ (named w h) (max d (2^142)+3) := by
  let D := HF.Formula.mem L M
  have i := Force.addContext Γ D
  have m := subsetRank (L:=L) (a.map i).high (get List.mem_cons_self)
    (Order.extra D (filterSubset s u))
  have z := ofRows (a.map i) (Graph.carryPair i pair) (unions.map i) (rows.map i) m
  exact (rank.cut z).enlarge (of_decide_eq_true rfl) (by omega)

/-- The bounding set can also be the whole level at any c below b. -/
theorem filterRankAt (a : CheckRank.Frame Γ b M) (j : Pf Γ (.mem c b) d)
    (lev : Pf Γ (level c L) l) (s : depth P ≤ 9000) (u : Pf Γ (Filter.spec P w L A ρ h) 0) :
    Pf Γ (.mem h M) (max (max d l) (2^100)+256) := by
  let D := HF.Formula.mem 0 h.succ
  have m := carry (Order.added D Γ) lev
  rw [renLevel] at m
  have z := Hit.mk (filterSubset s u) (of_decide_eq_true rfl)
  have low := inOfMem m z.fresh.start.pf
  have r := (done low).imp.all (small (boundedDepth h c))
  exact pad (ap (a.values.character h).right.pf (lowerOfBound j r)) (by omega)

theorem ofFilterLevel (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h)
    (j : Pf Γ (.mem c b) d) (lev : Pf Γ (level c L) l) :
    Pf Γ (named w h) (max (max d l) (2^142)+259) := by
  let D := HF.Formula.mem h M
  have i := Force.addContext Γ D
  have rank := filterRankAt a.high j lev s u
  have z := ofRows (a.map i) (Graph.carryPair i pair) (unions.map i) (rows.map i)
    (get List.mem_cons_self)
  exact (rank.cut z).enlarge (of_decide_eq_true rfl) (by omega)

/-- If L itself is in the level at c, lift its bound into the high stage. -/
theorem ofFilterIn (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (unions : Atoms.Equation.Unions Γ) (s : depth P ≤ 9000)
    (u : Pf Γ (Filter.spec P w L A ρ h) 0) (rows : Rows Γ w h)
    (j : Pf Γ (.mem c b) d) (lev : Pf Γ (inLevelF L c) l) :
    Pf Γ (named w h) (max (max d l) (2^142)+400) := by
  have ord := ordOfReg a.high.reg
  have un := a.high.ground.uniformAt (ordinalDown ord j)
  have high := liftBound ord j (lowerOfIn un lev)
  have rank := ap (a.high.values.character L).right.pf high
  exact pad (ofFilter a pair unions s u rows rank) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
