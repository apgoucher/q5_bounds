import Q5Bounds.Q5.Lower.Frontend.CodeMixedSegment
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBound

/-! # The ordinal segment is bounded by a member of the coordinate.

Open r ∈ τ containing every used index. If r ∈ β then the segment test
gives r ≤ j for a used j. Since j ∈ r this violates irreflexivity.
Comparability leaves β ∈ r or β = r, either of which puts β in τ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Theory (ordinalFormula)
open private smallSeg from Q5Bounds.Q5.Lower.Frontend.CodeMixedSegment
variable {n : Nat} {Γ : List (HF.Formula n)} {p t τ β r i : Fin n}

private theorem circular (E : EqEnv Γ)
    (o : Pf Γ (ordinalFormula r) 152) (bound : Hit Γ (allUsed p t τ r) 24)
    (u : Pf Γ (Table.used p t τ i) 48) (le : Hit Γ (orF (.mem r i) (.eq r i)) 48) :
    Pf Γ (.mem r r) 202 := by
  let A := HF.Formula.mem r i
  let B := HF.Formula.eq r i
  have h := bound.atSlot i
  rw [rename,Table.renUsed] at h
  have lo : Pf Γ (.mem i r) 49 := (h.ap u).pf
  have l := Order.Compose.trans (extra A o) (extra A lo)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have j := E.push B
  have b := ap (j.mem (j.symm (get (u:=B) (d:=0) List.mem_cons_self)) (j.refl r)) (extra B lo)
  exact Decide.Graph.casesOr le (of_decide_eq_true rfl) l b

private theorem boundExcluded (E : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula r) 152) (bound : Hit Γ (allUsed p t τ r) 24)
    (seg : Pf Γ (Table.segment p t τ β) 0) : Pf Γ (Force.N (.mem r β)) 253 := by
  let A := HF.Formula.mem r β
  have l := ((smallSeg seg r).left.under A).ap (get (d:=0) List.mem_cons_self)
  let B := andF (.mem 0 τ.succ) (andF (Table.used p.succ t.succ τ.succ 0)
    (orF (.mem r.succ 0) (.eq r.succ 0)))
  have j := added B (A :: Γ)
  have o' : Hit (B :: (A :: Γ).map (rename Fin.succ)) B 0 := l.right.opened
  have b := o'.right
  have v := (bound.under A).map j
  rw [renAllUsed] at v
  have self := circular (r:=r.succ) (p:=p.succ) (t:=t.succ) (τ:=τ.succ) (i:=0) (E.map (comp (plusHyp Γ A) j))
    (carry j (extra A o)) v b.left.pf b.right
  have bad : Pf (A :: Γ) (.mem r r) 250 :=
    l.right.elim (p:=.mem r r) (e:=202) (done self) (of_decide_eq_true rfl)
  have irr' : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact (ap (extra A (irr'.atSlot r).pf) bad).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem atUpper (k : Order.Compose.Joint.Ordinals.Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (seg : Pf Γ (Table.segment p t τ β) 0)
    (lt : Pf Γ (.mem r τ) 24) (bound : Hit Γ (allUsed p t τ r) 24)
    (ord : Pf Γ (ordinalFormula β) 0) : Pf Γ (.mem β τ) (2^110+120) := by
  have ro := ordinalDown o lt
  have no := boundExcluded k.ground.equality irr ro bound seg
  have cmp := k.compare (pad ord (by decide)) (pad ro (by decide))
  let A := HF.Formula.mem β r
  let B := Force.N A
  let E := k.ground.equality.push B
  have eq := ap (ap (extra B cmp) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B no)
  have l := Order.Compose.trans (extra A o) (extra A lt)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have h := ap (E.mem (E.symm eq) (E.refl τ)) (extra B lt)
  exact pad (Order.Compose.Joint.byStage (t:=β) (a:=r) (P:=.mem β τ)
    (of_decide_eq_true rfl) l h) (by decide)

theorem segmentSmall (k : Order.Compose.Joint.Ordinals.Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (seg : Pf Γ (Table.segment p t τ β) 0)
    (h : Pf Γ (jointBound p t τ) (2^110+170)) : Pf Γ (.mem β τ) (2^111) := by
  let B := andF (.mem 0 τ.succ) (allUsed p.succ t.succ τ.succ 0)
  let A := ordinalFormula β.succ
  have i := added B Γ
  have x := Hit.mk h ((jointSize ..).trans (by decide))
  have u := carry i seg
  rw [Table.renSeg] at u
  have v : Pf _ (ordinalFormula τ.succ) 48 := carry i o
  have ord := segmentOrdinal (k.ground.equality.map i) v u
  have z := atUpper (r:=0) (k.map (comp i (plusHyp _ A))) (.tail _ (i _ irr))
    (extra A v) (extra A u) (extra A x.opened.left.pf) (x.opened.right.under A)
    (get List.mem_cons_self)
  have y := cite (Q:=.mem β.succ τ.succ) ord ((ordDepth ..).trans (by decide)) (of_decide_eq_true rfl) z
  exact pad (x.elim (p:=.mem β τ) (e:=max 1024 (2^110+120)+3) (done y) (of_decide_eq_true rfl)) (by decide)

open GraphKit.Orders (coordinateF)
open Order.Compose (raw regularAt ordOfReg)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem outerSegment (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (irr : Order.closed n Table.noSelf ∈ Γ) (law : Order.closed n segmentLaw ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (h : Hit Γ (raw p) 72) (l : Hit Γ (raw t) 72) :
    Pf Γ (ex (andF (Table.segment p.succ t.succ τ.succ 0) (.mem 0 τ.succ))) (2^112) := by
  have o := ordOfReg (regularAt co)
  have u := boundsFromRaw k co h l
  let B := Table.segment p.succ t.succ τ.succ 0
  have i := added B Γ
  have v := carry i u
  rw [renJoint] at v
  have z : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := segmentSmall (τ:=τ.succ) (β:=0) (k.map i) (i _ irr) (carry i o) z v
  have s : Hit Γ (ex B) 8 := ⟨segmentOfSeparation law p t τ,
    by simp only [B,depth_ex,Table.depSegment]; decide⟩
  apply pad (d:=max 8 (2^111+36)+48) _ (by decide)
  refine s.elim (p:=ex (andF B (.mem 0 τ.succ))) (e:=2^111+36) ?_ ?_
  · unfold B
    rw [Line.rename_ex,Line.rename_and,Table.renSeg]
    refine Goal.witness (P:=andF (Table.segment p.succ.succ t.succ.succ τ.succ.succ 0)
      (.mem 0 τ.succ.succ)) 0 ?_
    rw [Line.rename_and,Table.renSeg]
    exact (done z).leftRight (done b)
  · simp only [B,depth_ex,depth_and,Table.depSegment,depth]; decide

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
