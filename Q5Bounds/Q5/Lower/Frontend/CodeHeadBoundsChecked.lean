import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionPair
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename
import Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck

/-! # Checked doubletons are forced doubletons

Construct two literal rows with empty tags. Decoding a child of the
given check and using uniqueness of checks gives one inclusion.
Realizing each of the two ground members gives the other inclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force (Pf Site get pad ap carry comp checkAt carryValid)
open Order.Compose (Hit)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Power.Recode.equality from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison
open private PairRows.point from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.EqLogic (memAt eqAt)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Dependent.Transition (doubleAt)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {a b c i x s r p y z : Fin n}

private theorem fromChoice (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (Atoms.EqLogic.active w p a c) Decide.H)
    (cb : Pf Γ (Atoms.EqLogic.active w p b c) Decide.H)
    (choice : Pf Γ (orF (.eq y a) (.eq y b)) 1140) :
    Pf Γ (memAt w p y c) (2^246+720) := by
  have h := Hit.mk choice (of_decide_eq_true rfl)
  refine Decide.Graph.casesOr (e:=2^246+700) (j:=2^246+700) h
    ((Atoms.Mem.memDepth ..).trans (by decide)) ?_ ?_
  · have j := Force.addContext Γ (.eq y a)
    have v := carryValid j vp
    exact Decide.assignChild (A.map j) v (Order.extra _ ca)
      (Decide.toForced (E.push _) (A.map j) v (get List.mem_cons_self))
  · have j := Force.addContext Γ (.eq y b)
    have v := carryValid j vp
    exact Decide.assignChild (A.map j) v (Order.extra _ cb)
      (Decide.toForced (E.push _) (A.map j) v (get List.mem_cons_self))

private theorem fromCheck (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (dbl : Pf Γ (doubleton i x s) 48) (rows : PairRows Γ a b r)
    (hz : Pf Γ (.mem z s) 24) (cy : Pf Γ (checkAt y z) 24) :
    Pf Γ (memAt w p y r) (2^246+720) := by
  have h := Hit.mk (Order.doubletonOut dbl hz) (of_decide_eq_true rfl)
  obtain ⟨l,r'⟩ := rows.both E w p
  refine Decide.Graph.casesOr (e:=2^246+700) (j:=2^246+700) h
    ((Atoms.Mem.memDepth ..).trans (by decide)) ?_ ?_
  · have j := Force.addContext Γ (.eq z i)
    have v := carryValid j vp
    have eq := Decide.checkedEqual (E.push _) (Decide.CheckUnique.Small.unique (u.map j))
      (pad (carryCheck j cy) (by decide)) (carryCheck j ca) (get List.mem_cons_self)
    exact Decide.assignChild (A.map j) v (pad (Order.extra _ l) (by decide))
      (Decide.toForced (E.push _) (A.map j) v eq)
  · have j := Force.addContext Γ (.eq z x)
    have v := carryValid j vp
    have eq := Decide.checkedEqual (E.push _) (Decide.CheckUnique.Small.unique (u.map j))
      (pad (carryCheck j cy) (by decide)) (carryCheck j cb) (get List.mem_cons_self)
    exact Decide.assignChild (A.map j) v (pad (Order.extra _ r') (by decide))
      (Decide.toForced (E.push _) (A.map j) v eq)

private theorem sameRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48)
    (rows : PairRows Γ a b r) : Pf Γ (eqAt w p r c) (2^247+2^246+24) := by
  refine Power.Recode.equality A vp (includeVia ?_) (includeVia ?_)
  · intro m Δ f j t y vt _ act
    have l := Decide.Graph.realiseAt (w.map f) t (E.map j) (carryPair j pair) (carry j zero)
      (u.map j) (carryCheck j cc) (pad (carry j (E.leftMem dbl)) (by decide)) (carryCheck j ca)
    have r' := Decide.Graph.realiseAt (w.map f) t (E.map j) (carryPair j pair) (carry j zero)
      (u.map j) (carryCheck j cc) (pad (carry j (E.rightMem dbl)) (by decide)) (carryCheck j cb)
    exact pad (fromChoice (A.map j) (E.map j) vt (pad l (by decide)) (pad r' (by decide))
      ((rows.map j).either (E.map j) act)) (by decide)
  · intro m Δ f j t y vt _ act
    have h := Decide.Graph.decode (w:=w.map f) (p:=t) (E.map j) (carryCheck j cc) act
    let P := andF (.mem 0 (f s).succ) (checkAt y.succ 0)
    have k : Hit (P :: Δ.map (rename Fin.succ)) P 0 :=
      ⟨get List.mem_cons_self,by unfold P; rw [GraphKit.depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
    have h' := Order.added P Δ
    have m' := comp j h'
    refine pad (h.exE (q:=memAt (w.map f) t y (f r)) (e:=2^246+720) ?_
      (by have := Decide.childDepth y (f s); unfold Decide.childAt at this; unfold price Force.K; omega)
      (Atoms.Mem.cheap (Atoms.Mem.memDepth ..) (by decide))) (by decide)
    rw [Atoms.EqLogic.renMem]
    exact fromCheck (s:=(f s).succ) (A.map m') (E.map m') (u.map m') (carryValid h' vt)
      (carryCheck m' ca) (carryCheck m' cb) (carry m' dbl) (rows.map m') k.left.pf k.right.pf

private theorem fromRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (rows : PairRows Γ a b r)
    (eq : Pf Γ (eqAt w p r c) (2^247+2^246+24)) :
    Pf Γ (doubleAt w p a b c) (2^247+2^246+2^245+10000) := by
  have lit : Pf Γ (doubleAt w p a b r) (2^247+9110+4) := by
    unfold doubleAt doubleton
    apply introEvery (by decide +kernel)
    intro m Δ f j u
    let σ : Fin 5 → Fin m := Fin.cases u (Fin.cases (f r) (three (f b) (f a) u))
    have v := carryValid j vp
    have d := A.map j
    exact PairRows.point (a:=f a) (b:=f b) d (E.map j) σ (rows.map j) v
      (pad (ap (d.here.refl _ _) v) (by decide)) (pad (ap (d.here.refl _ _) v) (by decide))
  let l := 2^247+2^246+2^245
  have refl (v : Fin n) : Pf Γ (eqAt w p v v) l := pad (ap (A.here.refl p v) vp) (by decide)
  have h := Force.addContext Γ (eqAt w p r c)
  have rev := (A.map h).symmetry (x:=r) (y:=c) (carryValid h vp) (get List.mem_cons_self)
  have fwd : Pf Γ (eqAt w p r c) l := pad eq (by decide)
  have bwd : Pf Γ (eqAt w p c r) l := pad (rev.inlineProof eq) (by decide)
  have e : EqualAt Γ w p (three a b r) (three a b c) l :=
    ⟨Fin.cases (refl a) (Fin.cases (refl b) (Fin.cases fwd fun j => j.elim0)),
      Fin.cases (refl a) (Fin.cases (refl b) (Fin.cases bwd fun j => j.elim0))⟩
  have sz : depth (doubleton (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (e.transfer A vp (by decide) sz) lit) (by decide +kernel)

open Atoms.Equation (openOne)
local notation "op" => VonNeumannArithmetic.ordered

theorem checkedDoubleTight (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48) :
    Pf Γ (doubleAt w p a b c) (2^247+2^246+2^245+20000) := by
  have sm : depth (doubleAt w p a b c) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (doubleton (0:Fin 3) 1 2)
      p w.carrier w.order (three a b c)).trans (by decide +kernel)
  let d := 2^247+2^246+2^245+10000
  refine pad (openOne (e:=d+144) zero (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Θ j blank
  refine pad (openOne (e:=d+96) (Order.makePairs (carryPair j pair) a.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Ξ k l
  have jk := comp j k
  refine pad (openOne (e:=d+48) (Order.makePairs (carryPair jk pair) b.succ.succ 1)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename]; exact sm) ?_) (by decide)
  intro Λ g r'
  have f := comp jk g
  refine pad (openOne (e:=d) (Atoms.Equation.makeSet (carryPair f pair) 1 0)
    (of_decide_eq_true rfl) (by rw [depth_rename,depth_rename,depth_rename]; exact sm) ?_) (by decide)
  intro Φ m o
  have all := comp f m
  have l' : Pf Φ (op a.succ.succ.succ.succ 3 2) 0 := carry (comp g m) l
  have r'' : Pf Φ (op b.succ.succ.succ.succ 3 1) 0 := carry m r'
  have rows : PairRows Φ a.succ.succ.succ.succ b.succ.succ.succ.succ 0 :=
    ⟨3,2,1,carry (comp (comp k g) m) blank,l',r'',pad o (by decide)⟩
  have eq := sameRows (A.map all) (E.map all) (carryPair all pair) (carry all zero)
    (u.map all) (carryValid all vp) (carryCheck all ca) (carryCheck all cb) (carryCheck all cc)
    (carry all dbl) rows
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  unfold doubleAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  exact fromRows (A.map all) (E.map all) (carryValid all vp) rows eq

theorem checkedDouble (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (u : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c s) 512) (dbl : Pf Γ (doubleton i x s) 48) :
    Pf Γ (doubleAt w p a b c) (2^248) :=
  pad (checkedDoubleTight A E pair zero u vp ca cb cc dbl) (by decide)

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

