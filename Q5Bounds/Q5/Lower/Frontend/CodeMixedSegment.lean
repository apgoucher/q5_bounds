import Q5Bounds.Q5.Lower.Frontend.CodeMixedHigh

/-! # The segment bounded by the used indices is an ordinal.

From a ∈ β retain the witness j ∈ τ for a ≤ j. For x ∈ a we have
x ∈ j by transitivity of j in the strict case and by substitution
in the equality case. The same j certifies x ∈ β. Every member of β
is transitive because it already belongs to τ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {p t τ β a x j : Fin n}

private theorem smallSeg (seg : Pf Γ (Table.segment p t τ β) 0) (a : Fin n) :
    Hit Γ (iffF (.mem a β) (Table.side p t τ a)) 2 :=
  (Hit.mk seg ((Table.depSegment p t τ β).le.trans (by decide))).atSlot a

private theorem reuseIndex (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (u : Pf Γ (.mem j τ) 24) (used : Pf Γ (Table.used p t τ j) 48)
    (aj : Hit Γ (orF (.mem a j) (.eq a j)) 48)
    (xa : Pf Γ (.mem x a) 0) : Pf Γ (Table.under p t τ x) 340 := by
  let A := HF.Formula.mem a j
  let B := HF.Formula.eq a j
  have h := ordinalDown o u
  have l := Order.Compose.trans (extra A h) (t:=a) (get (u:=A) (d:=0) List.mem_cons_self) (extra A xa)
  have z := E.push B
  have r := ap (z.mem (z.refl x) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B xa)
  have m := Decide.Graph.casesOr aj (of_decide_eq_true rfl) l r
  have q := Switch.left (B:=.eq x j) m (of_decide_eq_true rfl)
  have w := (done u).leftRight ((done used).leftRight (done q))
  have out : Goal Γ (Table.under p t τ x) 278 := by
    refine Goal.witness j ?_
    rw [Line.rename_and,Line.rename_and,Table.renUsed]
    exact w
  apply pad (out ?_) (by decide)
  simp only [Table.under,depth_ex,depth_and,Switch.orDepth,usedDepth,depth]; decide

private theorem segmentDown (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (seg : Pf Γ (Table.segment p t τ β) 0)
    (aβ : Pf Γ (.mem a β) 0) (xa : Pf Γ (.mem x a) 0) :
    Pf Γ (.mem x β) 520 := by
  have w := (smallSeg seg a).left.ap aβ
  have f := (smallSeg seg x).right
  have h := Order.Compose.trans o w.left.pf xa
  have z : Pf Γ (Table.under p t τ x) 388 := by
    let P := andF (.mem 0 τ.succ) (andF (Table.used p.succ t.succ τ.succ 0)
      (orF (.mem a.succ 0) (.eq a.succ 0)))
    have k := added P Γ
    have b : Hit (P :: Γ.map (rename Fin.succ)) P 0 := w.right.opened
    have up := carry k o
    rw [renOrd] at up
    refine w.right.elim (e:=340) ?_ ?_
    · have ans : Pf (P :: Γ.map (rename Fin.succ)) (Table.under p.succ t.succ τ.succ x.succ) 340 :=
        reuseIndex (p:=p.succ) (t:=t.succ) (τ:=τ.succ) (j:=0) (a:=a.succ) (x:=x.succ)
          (E.map k) up b.left.pf b.right.left.pf b.right.right (carry k xa)
      simp only [Table.under,Line.rename_ex,Line.rename_and,Table.renUsed]
      exact done ans
    · simp only [Table.under,depth_ex,depth_and,Switch.orDepth,usedDepth,depth]; decide
  exact pad (f.ap (((done h).leftRight (done z)) f.assume.size)).pf (by decide)

theorem segmentOrdinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (seg : Pf Γ (Table.segment p t τ β) 0) : Pf Γ (ordinalFormula β) 1024 := by
  let A := HF.Formula.mem 0 β.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have i := added A Γ
  have j := added B (A :: Γ.map (rename Fin.succ))
  have k := comp i j
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have v := carry k seg
  have w := carry i seg
  rw [Table.renSeg] at v w
  have z := segmentDown (τ:=τ.succ.succ) (a:=1) (x:=0) (E.map k) (carry k o) v (carry j a) (get List.mem_cons_self)
  have y := ((smallSeg w 0).left.ap a).left
  have q : Hit (A :: Γ.map (rename Fin.succ)) (ordinalFormula τ.succ) 48 :=
    ⟨carry i o,(ordDepth ..).trans (by decide)⟩
  have tr := (q.right.atSlot 0).ap y.pf
  have u : Goal Γ (transitiveFormula β) 532 := (done z).imp.all.imp.all
  exact pad (u.leftRight (done tr.pf).imp.all ((ordDepth β).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
