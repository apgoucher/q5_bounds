import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld

/-! # Inserting old children in the later name

For an edge E(a,b), the double union of E contains b. The singleton
of an early condition belongs to the power set of the early carrier.
The fixed product bound therefore contains the required tagged row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private Hierarchy.FirstHead.doubleMem from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge

private theorem output (D : Order.EqEnv Γ) (j : Pf Γ (join E S) 0) (k : Pf Γ (join S R) 0)
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (.mem b R) (2^246+256) := by
  have h := Hit.mk ab (of_decide_eq_true rfl)
  refine pad (Union.single (Q:=.mem b R) (d:=1000) h (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ i row small
  have o := row.left
  refine pad (Union.single (d:=800) o small ?_) (by decide)
  intro Θ l single small'
  refine pad (Union.single (d:=600) single small' ?_) (by decide)
  intro Λ m both _
  have lm := comp l m
  have full := comp i lm
  have D' := D.map full
  have into := joinIntro (S:=E.succ.succ.succ) (T:=S.succ.succ.succ) (carry full j)
    (carry lm row.right.pf) (D'.rightMem both.right.right.pf)
  exact pad (joinIntro (S:=S.succ.succ.succ) (T:=R.succ.succ.succ) (carry full k) into
    (D'.rightMem both.right.left.pf)) (by decide)

private theorem room (D : Order.EqEnv Γ) (j : Pf Γ (join E S) 0) (k : Pf Γ (join S R) 0)
    (pw : Pf Γ (pow w.carrier P) 0) (pr : Normal.ProductBound Γ R P H)
    (vp : Pf Γ (Force.valid w p) 512) (ab : Pf Γ (entry E a b) (2^246))
    (c₀ : Pf Γ (doubleton p p c) 0) (o : Pf Γ (op b c z) 0) :
    Pf Γ (.mem z H) (2^246+2000) := by
  have range := output D j k ab
  have tag := Hierarchy.FirstHead.doubleMem D pw (pad c₀ (by decide)) vp vp
  let A := HF.Formula.mem b R
  let B := HF.Formula.mem c P
  have i : Force.extend id Γ (B::A::Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have res := pr i b c z (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (carry i o) (by decide))
  exact pad ((res.inlineProof (Order.extra A tag)).inlineProof range) (by decide)

private theorem put (tab : BoundedName.Table Γ test (params w x E) H Y)
    (mem : Pf Γ (.mem z H) (2^246+2000)) (o : Pf Γ (op b c z) 0)
    (c₀ : Pf Γ (doubleton p p c) 0) (vp : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (.mem z Y) (2^246+2200) := by
  have h : Order.Compose.Goal Γ (fields w x E z b c p a) (2^246+120) := by
    unfold fields
    exact ((done o).leftRight ((done c₀).leftRight ((done vp).leftRight
      ((done act).leftRight (done ab))))).raise (by decide)
  have row : Order.Compose.Goal Γ (clause w x E z) (2^246+168) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=2^246+156) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+144) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+132) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=2^246+120) a ?_
    rw [fieldsMap]
    exact h
  rw [←evalRow] at row
  exact pad (tab.put (e:=2^246+168) mem (row ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by decide)

private theorem mark (s : Name Γ w x E Y) (D : Order.EqEnv Γ)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) 512)
    (rp : Pf Γ (edge v r p) (2^239)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) (c₀ : Pf Γ (doubleton p p c) 0)
    (o : Pf Γ (op b c z) 0) :
    Pf Γ (Atoms.EqLogic.active v r b Y) (2^246+2400) := by
  obtain ⟨_,_,_,_,j,k,pw,pr,tab⟩ := s.bound
  have mem := room D j k pw pr early ab c₀ o
  have m := put tab mem o c₀ early act ab
  have ent := Decide.Graph.entryIntro o m
  exact pad (Filter.activateAt vr vp rp c₀ ent (by decide)) (by decide)

theorem Name.insert (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) 512)
    (rp : Pf Γ (edge v r p) (2^239)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (Atoms.EqLogic.active v r b Y) (2^247) := by
  have small := (Atoms.EqLogic.activeDepth v r b Y).trans (show _ ≤ 256 by decide)
  refine pad (openOne (q:=Atoms.EqLogic.active v r b Y) (e:=2^246+2600)
    (Atoms.Equation.makeSet C.pair p p) (of_decide_eq_true rfl) small ?_) (by decide)
  intro Ξ i tag
  refine pad (openOne (q:=rename Fin.succ (Atoms.EqLogic.active v r b Y))
    (e:=2^246+2400) (Order.makePairs (carryPair i C.pair) b.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ j o
  have ij := comp i j
  rw [Line.rename_comp]
  exact mark (c:=1) (z:=0) (b:=b.succ.succ) (a:=a.succ.succ) (s.map ij) (C.E.map ij)
    (carryValid ij vr) (carryValid ij vp) (carryEdge ij rp) (carryValid ij early)
    (carryActive ij act) (carry ij ab) (carry j tag) o

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end
