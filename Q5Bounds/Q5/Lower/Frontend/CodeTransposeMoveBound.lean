import Q5Bounds.Q5.Lower.Frontend.CodeMixedMoves

/-! # The raw index clauses jointly bound every used index

Choose the larger ordinal bound. An occurrence in either source yields
membership in that bound regardless of whether the row ever fires.
The segment is a single separation inside the coordinate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open Order.Compose (idx indices raw renIdx renHas renOrd ordOfReg regularAt trans ordinalDown)
open Order.Compose.Joint.Ordinals (Inputs Rise chooseBound)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (hasF)
variable {u v r x y k : Fin n}

open private Order.Compose.Joint.Ordinals.Rise.index
  from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex

def allUsed (p t τ r : Fin n) :=
  HF.Formula.all ((Table.used p.succ t.succ τ.succ 0).imp (.mem 0 r.succ))

def jointBound (p t τ : Fin n) :=
  ex (andF (.mem 0 τ.succ) (allUsed p.succ t.succ τ.succ 0))

theorem jointSize (p t τ : Fin n) : depth (jointBound p t τ) ≤ 100 := by
  simp only [jointBound,allUsed,depth_ex,depth_and,usedDepth,depth]
  decide

theorem renAllUsed (f : Fin n → Fin m) :
    rename f (allUsed p t τ r) = allUsed (f p) (f t) (f τ) (f r) := by
  simp only [allUsed,rename,Table.renUsed]
  rfl

theorem renJoint (f : Fin n → Fin m) :
    rename f (jointBound p t τ) = jointBound (f p) (f t) (f τ) := by
  simp only [jointBound,Line.rename_ex,Line.rename_and,renAllUsed]
  rfl

private theorem increase (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (idx p τ u) 24) (l : Rise Γ u r) (i x y : Fin n) :
    Pf (hasF p τ i x y :: Γ) (.mem i r) 182 := by
  let P := hasF p τ i x y
  have h : Hit Γ ((hasF p τ i x y).imp (.mem i u)) 30 :=
    ((b.atSlot i).atSlot x).atSlot y
  have j := plusHyp Γ P
  exact Order.Compose.Joint.Ordinals.Rise.index (l.map j) (e.map j) (extra P o)
    (pad ((h.under P).ap (get (d:=0) List.mem_cons_self)).pf (by decide))

private theorem atUsed (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (h : Hit Γ (idx p τ u) 24) (k : Hit Γ (idx t τ v) 24)
    (l : Rise Γ u r) (w : Rise Γ v r) (ui : Pf Γ (Table.used p t τ i) 0) :
    Pf Γ (.mem i r) 298 := by
  have sm := usedDepth p t τ i
  rw [Table.used,depth_ex,depth_ex] at sm
  refine openPair ui (by omega) (of_decide_eq_true rfl) ?_
  intro Θ f z
  have a := h.map f
  have b := k.map f
  rw [renIdx] at a b
  have t' := carry f o
  rw [renOrd] at t'
  exact Graph.casesOr ⟨z,by omega⟩ (of_decide_eq_true rfl)
    (increase (e.map f) t' a (l.map f) i.succ.succ 1 0)
    (increase (e.map f) t' b (w.map f) i.succ.succ 1 0)

private theorem atBound (e : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (h : Hit Γ (idx p τ u) 24) (k : Hit Γ (idx t τ v) 24)
    (l : Rise Γ u r) (w : Rise Γ v r) (rt : Pf Γ (.mem r τ) 24) :
    Pf Γ (jointBound p t τ) (2^101) := by
  have j := Order.added (Table.used p.succ t.succ τ.succ 0) Γ
  have a := h.map j
  have b := k.map j
  rw [renIdx] at a b
  have g := atUsed (i:=0) (r:=r.succ) (e.map j) (carry j o) a b (l.map j) (w.map j)
    (get List.mem_cons_self)
  have out : Goal Γ (jointBound p t τ) 340 := by
    refine Goal.witness r ?_
    rw [Line.rename_and,renAllUsed]
    exact (done rt).leftRight (done g).imp.all
  exact pad (out ((jointSize ..).trans (by decide))) (by decide)

theorem boundByIndices (k : Inputs Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (h : Hit Γ (indices p τ) 123) (j : Hit Γ (indices t τ) 123) :
    Pf Γ (jointBound p t τ) (2^110+170) := by
  let P := andF (.mem 0 τ.succ) (idx p.succ τ.succ 0)
  let Q := andF (.mem 0 τ.succ.succ) (idx t.succ.succ τ.succ.succ 0)
  let i := Order.added P Γ
  have q := j.map i
  rw [indices,Line.rename_ex,Line.rename_and,renIdx] at q
  let a := Order.added Q (P :: Γ.map (rename Fin.succ))
  let b := comp i a
  have l := h.opened.right.map a
  rw [renIdx] at l
  have ox := carry b o
  rw [renOrd] at ox
  refine h.elim (p:=jointBound p t τ) (e:=2^110+122) ?_ ((jointSize ..).trans (by decide))
  rw [renJoint]
  refine q.elim (e:=2^110+74) ?_
  rw [renJoint]
  intro size
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  exact atBound ((k.map b).ground.equality.weaken w) ord
    ⟨l.pf.weaken w,l.size⟩ ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m

theorem boundsFromRaw (k : Inputs Γ) (co : Pf Γ (coordinateF τ) 0)
    (h : Hit Γ (raw p) 72) (j : Hit Γ (raw t) 72) :
    Pf Γ (jointBound p t τ) (2^110+170) := by
  have a := h.fields.right.right.atSlot τ
  have b := j.fields.right.right.atSlot τ
  simp only [rename,renCoord,indices,Line.rename_ex,Line.rename_and,renIdx] at a b
  exact boundByIndices k (ordOfReg (regularAt co)) (a.ap co) (b.ap co)

def segmentTest : HF.Formula 4 := Table.under 1 2 3 0
def segmentLaw := PathSeparate.sepF segmentTest

theorem segmentOfSeparation (h : Order.closed n segmentLaw ∈ Γ) (p t τ : Fin n) :
    Pf Γ (ex (Table.segment p.succ t.succ τ.succ 0)) 8 := by
  have sm : depth segmentTest ≤ 1000 := by
    simp only [segmentTest,Table.under,depth_ex,depth_and,usedDepth,Switch.orDepth,depth]
    decide
  have q := PathSeparate.reopen (n:=3) segmentTest (by decide) sm τ
    (SetArithmetic.three p t τ) h
  exact q

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
