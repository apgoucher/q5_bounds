import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTables

/-! A checked ground payload satisfying the appropriate row test
at p is forced to be a member of the chosen name at p. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}

private theorem put (h : Table Γ (test k) A.slots J U) (l : Pf Γ (.mem r J) d)
    (o : Pf Γ (op E c r) d) (tag : Pf Γ (doubleton p p c) d)
    (vp : Pf Γ (.mem p A.C) d) (ck : Pf Γ (checkAt E z) d)
    (law : Pf Γ (payload k A p z) d) :
    Pf Γ (.mem r U) (d+192) := by
  have b : Goal Γ (fields k A r E c p z) (d+96) := by
    unfold fields
    exact ((done o).leftRight ((done tag).leftRight
      ((done vp).leftRight ((done ck).leftRight (done law))))).raise (by omega)
  have u : Goal Γ (clause k A r) (d+144) := by
    unfold clause
    refine Goal.witness (d:=d+132) E ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+120) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+108) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+96) z ?_
    rw [fieldsMap]
    exact b
  rw [← eval] at u
  exact pad (h.put (e:=d+144) l (u ((depth_rename ..).le.trans
    ((test k).size.trans (by decide))))) (by omega)

private theorem writeAt (h : Table Γ (test k) A.slots J U)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (pp : Pf Γ (edge A.head p p) (2^239))
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d)
    (tag : Pf Γ (doubleton p p c) 0) (o : Pf Γ (op E c r) 0)
    (room : Pf Γ (.mem r J) (2^245)) :
    Pf Γ (Atoms.EqLogic.active A.head p E U) (max d (2^245)+320) := by
  let l := max d (2^245)
  have m := put (d:=l) h (pad room (le_max_right ..))
    (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _))
    (pad vp (by unfold l; omega)) (pad ck (Nat.zero_le _)) (pad law (le_max_left ..))
  have x := Decide.Graph.entryIntro o m
  exact pad (Filter.activateAt vp vp pp tag x (by unfold l; omega)) (by unfold l; omega)

theorem activate (h : Table Γ (test k) A.slots J U)
    (sp : Space Γ A.head X J) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (space : Pf Γ (checkAt X W) 0) (mem : Pf Γ (.mem z W) 1536)
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d) :
    Pf Γ (Atoms.EqLogic.active A.head p E U) (max d (2^245)+460) := by
  let pair := paid.basis.pair
  let C := doubleton p.succ p.succ 0
  let P := op E.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have extra := Force.addContext Γ (.mem z W)
  have basis := paid.basis.map extra
  have act := (HeadForcing.putCheck (w:=A.head) (p:=p) basis.ords.ground.equality
    basis.pair (Order.extra _ paid.zero) basis.unique (Order.extra _ space)
    (get List.mem_cons_self) (Order.extra _ ck)).inlineProof mem
  have room : Pf Ξ (.mem 0 J.succ.succ) (2^245) := by
    let L := Atoms.EqLogic.active (A.head.map (Fin.succ ∘ Fin.succ))
      p.succ.succ E.succ.succ X.succ.succ
    have e : Force.extend id Ξ (L :: Ξ) := Atoms.EqLogic.keep (fun _ s => .tail _ s)
    have a := sp (comp g e) E.succ.succ p.succ.succ 1 0 (carryValid (comp g e) vp)
      (get (u:=L) List.mem_cons_self) (Order.extra _ c) (Order.extra _ o)
    exact pad (a.inlineProof (carryActive g act)) (by decide)
  have t := h.map g
  rw [slotsMap] at t
  have l := carry g law
  rw [payloadMap] at l
  have r := writeAt t (carryValid g vp)
    (carryEdge g (pad (ap (O.refl p) vp) (by decide))) (carryCheck g ck) l c o room
  let b := max d (2^245)
  have sz := (Atoms.EqLogic.activeDepth A.head p E U).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair i pair) E.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active A.head p E U)) (e:=b+320)
    (by rw [Line.rename_comp]; exact pad r (by unfold b; omega))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have out := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active A.head p E U) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad out (by unfold b; omega)

theorem write (h : Table Γ (test k) A.slots J U)
    (sp : Space Γ A.head X J) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (space : Pf Γ (checkAt X W) 0) (mem : Pf Γ (.mem z W) 1536)
    (ck : Pf Γ (checkAt E z) 0) (law : Pf Γ (payload k A p z) d) :
    Pf Γ (memAt A.head p E U) (max d (2^245)+512) :=
  pad (Decide.childMember D vp (activate h sp paid O vp space mem ck law))
    (by unfold Force.T; omega)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

