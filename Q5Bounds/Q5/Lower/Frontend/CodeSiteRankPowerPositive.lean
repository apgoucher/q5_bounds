import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerCriterion

/-! # The filter for recoding one ambient subset
The positive assertion governs all common extensions below q and
a given low condition. It refers to the whole final site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

def positive (w : Site n) (q s x y : Fin n) :=
  let W := w.map Fin.succ
  HF.Formula.all ((Force.valid W 0).imp ((edge W 0 q.succ).imp
      ((edge W 0 s.succ).imp (memAt W 0 x.succ y.succ))))

theorem positiveMap (f : Fin n → Fin m) :
    rename f (positive w q0 s x y) = positive (w.map f) (f q0) (f s) (f x) (f y) := by
  unfold positive
  simp only [rename,Atoms.EqLogic.renMem]
  rfl

theorem positiveSize (w : Site n) (q s x y : Fin n) : depth (positive w q s x y) ≤ 90 := by
  have h : depth (memAt (w.map Fin.succ) 0 x.succ y.succ) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [positive,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

def dataAt (w : Site n) (q y u r x c s : Fin n) : HF.Formula n :=
  andF (andF (op x c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (named w x))
      (andF (Atoms.EqLogic.active w s x u) (positive w q s x y)))

def test (w : Site n) (q y u r : Fin n) : HF.Formula n :=
  ex (ex (ex (dataAt (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ u.succ.succ.succ r.succ.succ.succ 2 1 0)))

def description (w : Site n) (q y u H z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 H.succ)
    (test (w.map Fin.succ) q.succ y.succ u.succ 0)))

theorem dataMap (f : Fin n → Fin m) :
    rename f (dataAt w q0 y u r x c s) =
      dataAt (w.map f) (f q0) (f y) (f u) (f r) (f x) (f c) (f s) := by
  simp only [dataAt,Line.rename_and,positiveMap]
  rfl

theorem testMap (f : Fin n → Fin m) :
    rename f (test w q0 y u r) = test (w.map f) (f q0) (f y) (f u) (f r) := by
  simp only [test,Line.rename_ex,dataMap]
  rfl

theorem descriptionMap (f : Fin n → Fin m) :
    rename f (description w q0 y u H z) =
      description (w.map f) (f q0) (f y) (f u) (f H) (f z) := by
  simp only [description,iffF,Line.rename_and,rename,testMap]
  rfl

theorem dataSize (w : Site n) (q y u r x c s : Fin n) :
    depth (dataAt w q y u r x c s) ≤ 110 := by
  have a := activeDepth w s x u
  have b := positiveSize w q s x y
  have o := Graph.ordDepth x c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [dataAt,depth_and,named,Force.valid,depth]
  omega

theorem testSize (w : Site n) (q y u r : Fin n) :
    depth (test w q y u r) ≤ 120 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (dataSize ..) 3) 3) 3) (by decide)

theorem descriptionSize (w : Site n) (q y u H z : Fin n) :
    depth (description w q y u H z) ≤ 150 := by
  have h := testSize (w.map Fin.succ) q.succ y.succ u.succ 0
  simp only [description,iffF,depth_and,depth]
  omega

def filterTest := test (n:=7) ⟨4,5,6⟩ 1 2 3 0
def rule := GroundRules.Rule.separate (n:=6) filterTest (by decide)
  ((testSize ..).trans (by decide))

structure Sheet (Γ : List (HF.Formula n)) (w : Site n) (q y u H z : Fin n) : Prop where
  law : Pf Γ (description w q y u H z) 0

theorem Sheet.map (h : Sheet Γ w q0 y u H z) (i : Force.extend f Γ Δ) :
    Sheet Δ (w.map f) (f q0) (f y) (f u) (f H) (f z) :=
  ⟨by rw [← descriptionMap]; exact carry i h.law⟩

theorem Sheet.atRow (h : Sheet Γ w q0 y u H z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r H) (test w q0 y u r))) 2 := by
  have a := Hit.mk h.law ((descriptionSize ..).trans (by decide))
  unfold description at a
  have g := a.atSlot r
  simp only [iffF,Line.rename_and,rename,testMap] at g
  exact g

theorem Sheet.sub (h : Sheet Γ w q0 y u H z) : Pf Γ (sub z H) 512 := by
  have i := Order.added (.mem 0 z.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left
  exact pad ((done t.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Sheet.selected (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w q0 y u r) 51 :=
  ((h.atRow r).left.ap l).right

theorem withSheet (ready : GroundRules.Ready Γ [rule]) (w : Site n) (q y u H : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f q) (f y) (f u) (f H) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  have i : GroundRules.Rule.separate (n:=6) filterTest (by decide)
      ((testSize ..).trans (by decide)) ∈ [rule] := List.mem_cons_self
  have h := ready.separate i H
    (Fin.cases q (Fin.cases y (Fin.cases u (three w.carrier w.order w.names))))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filterTest,testMap] at h
  let P := description (w.map Fin.succ) q.succ y.succ u.succ H.succ 0
  have e : Pf Γ (ex P) 14 := h
  have sz : depth (ex P) ≤ 430 := by
    have l : depth P ≤ 150 := descriptionSize ..
    rw [depth_ex]; omega
  have bad := body (Order.added P Γ) 0 ⟨get List.mem_cons_self⟩
  exact pad (e.exE (q:=.bot) bad (Order.room sz) (of_decide_eq_true rfl)) (by omega)

theorem Sheet.put (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op x c r) d) (tag : Pf Γ (doubleton s s c) d) (vs : Pf Γ (Force.valid w s) d)
    (live : Pf Γ (named w x) d) (act : Pf Γ (Atoms.EqLogic.active w s x u) d)
    (p : Pf Γ (positive w q0 s x y) d) : Pf Γ (.mem r z) (d+160) := by
  have b : Goal Γ (dataAt w q0 y u r x c s) (d+72) := by
    unfold dataAt
    exact (((done o).leftRight (done tag)).leftRight
      (((done vs).leftRight (done live)).leftRight ((done act).leftRight (done p)))).raise
      (by omega)
  have a : Goal Γ (test w q0 y u r) (d+108) := by
    unfold test
    refine Goal.witness (d:=d+96) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+84) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+72) s ?_
    simp only [dataMap]
    exact b
  have step := (h.atRow r).right
  exact pad (ap step.pf (((done l).leftRight a) step.assume.size)) (by omega)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
