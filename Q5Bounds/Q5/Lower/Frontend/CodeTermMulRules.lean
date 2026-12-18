import Q5Bounds.Q5.Lower.Frontend.CodeTermAdd

/-! # Three closed set principles and their specializations for multiplication

Advancing from a previous product c adds the fixed parameter on the right.
The numerical addition sentence is used as a hypothesis at the small local
rank. It can be discharged after induction on the product index. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Root (Num zero succ plus times)
open SetArithmetic (rename two three)
open Translation
open Addition (cap D Good Fact sum)
open GraphKit (depth)
open Line.CheckChild (applyAll)
open Q5Bounds.Frontend.Proof hiding budget
open private Reflection.erase from Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

abbrev product (r t c : Num F) := graph3 .mul r t (nu c)

abbrev seedF : HF.Formula 0 :=
  .all (.all (.imp (rename (fun _ => 1) S.domain)
    (.imp (rename (fun _ => 0) S.zero) (rename (three 1 0 0) S.mul))))

abbrev advanceF : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.imp (rename (three 4 3 2) S.mul)
    (.imp (rename (two 3 1) S.succ)
      (.imp (rename (three 2 4 0) S.add) (rename (three 4 1 0) S.mul))))))))

abbrev uniqueF : HF.Formula 0 :=
  .all (.all (.all (.all (.imp (rename (three 3 2 1) S.mul)
    (.imp (rename (three 3 2 0) S.mul) (.eq 1 0))))))

theorem seedDepth : depth seedF = 133 := by decide +kernel
theorem advanceDepth : depth advanceF = 137 := by decide +kernel
theorem uniqueDepth : depth uniqueF = 135 := by decide +kernel

structure Laws : Prop where
  seed : Fact start seedF cap
  advance : Fact start advanceF cap
  unique : Fact start uniqueF cap

theorem getSeed (law : Fact Γ seedF d) (r : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu zero) d)
    (nr : D Γ (Positive.natural (nu r)) d) (zz : D Γ (empty (nu zero)) d) :
    D Γ (product r zero zero) (d+6) := by
  have h := applyAll (by decide +kernel) law a
  have q := applyAll (by decide +kernel) h b
  let w : Fin 2 → Raw F := Fin.cases (nu zero) (Fin.cases (nu r) Fin.elim0)
  change D Γ ((Line.read (rename (fun _ => 1) S.domain) w).imp
    ((Line.read (rename (fun _ => 0) S.zero) w).imp
      (Line.read (rename (three 1 0 0) S.mul) w))) _ at q
  rw [Line.read_rename,Line.read_rename,Line.read_rename,SetArithmetic.three_map] at q
  exact ((q.mp nr).mp zz).enlarge (by simp) (by omega)

theorem getAdvance (law : Fact Γ advanceF d) (r t c : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu t) d) (g : Good Γ (nu c) d)
    (b' : Good Γ (nu (succ t)) d) (g' : Good Γ (nu (plus c r)) d)
    (bt : D Γ (successor (nu t) (nu (succ t))) d)
    (gc : D Γ (sum c r (plus c r)) d)
    (p : D Γ (product r t c) d) :
    D Γ (product r (succ t) (plus c r)) (d+13) := by
  have h := applyAll (by decide +kernel) law a
  have i := applyAll (by decide +kernel) h b
  have j := applyAll (by decide +kernel) i g
  have l := applyAll (by decide +kernel) j b'
  have q := applyAll (by decide +kernel) l g'
  let w : Fin 5 → Raw F := Fin.cases (nu (plus c r)) (Fin.cases (nu (succ t)) (Fin.cases
    (nu c) (Fin.cases (nu t) (Fin.cases (nu r) Fin.elim0))))
  change D Γ ((Line.read (rename (three 4 3 2) S.mul) w).imp
    ((Line.read (rename (two 3 1) S.succ) w).imp
      ((Line.read (rename (three 2 4 0) S.add) w).imp
        (Line.read (rename (three 4 1 0) S.mul) w)))) _ at q
  simp only [Line.read_rename,SetArithmetic.three_map,SetArithmetic.two_map] at q
  exact (((q.mp p).mp bt).mp gc).enlarge (by simp) (by omega)

theorem getUnique (law : Fact Γ uniqueF d) (r t c z : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu t) d)
    (g : Good Γ (nu c) d) (g' : Good Γ (nu z) d)
    (p : D Γ (product r t c) d) (u : D Γ (product r t z) d) :
    D Γ (nameEquality (nu c) (nu z)) (d+10) := by
  have h := applyAll (by decide +kernel) law a
  have i := applyAll (by decide +kernel) h b
  have j := applyAll (by decide +kernel) i g
  have q := applyAll (by decide +kernel) j g'
  let w : Fin 4 → Raw F := Fin.cases (nu z) (Fin.cases (nu c) (Fin.cases
    (nu t) (Fin.cases (nu r) Fin.elim0)))
  change D Γ ((Line.read (rename (three 3 2 1) S.mul) w).imp
    ((Line.read (rename (three 3 2 0) S.mul) w).imp
      (Line.read (.eq 1 0) w))) _ at q
  simp only [Line.read_rename,SetArithmetic.three_map] at q
  rw [Line.read_ambient (.eq ..)] at q
  exact ((q.mp p).mp u).enlarge (by simp) (by omega)

private theorem instantiateAt {op : Guards.Op} (law : Ref Γ (statement op F)) (r t c : Num F) :
    Deduction Γ (body3 op r t c) cap (d+3) := by
  have lo : 4096 ≤ cap := by decide
  have p : D Γ (statement op F) d := Line.CheckChild.assume law
  unfold statement at p
  have u : Deduction Γ (body1 op r) cap (d+1) := by
    have eq : inst (body1 op (number (F:=.num::F) .here)) (VariableSubstitution.instantiateFreeTop r) =
        body1 op r := by rw [substBody1]; rfl
    rw [← eq]
    apply (p.allE r).enlarge _ le_rfl
    have a := bodyRank1 op (number (F:=.num::F) .here)
    omega
  unfold body1 at u
  have v : Deduction Γ (body2 op r t) cap (d+2) := by
    have eq : inst (body2 op (r.weakenFree Kind.num) (number .here))
        (VariableSubstitution.instantiateFreeTop t) = body2 op r t := by
      rw [substBody2,Reflection.erase]; rfl
    rw [← eq]
    apply (u.allE t).enlarge _ le_rfl
    have a := bodyRank2 op (r.weakenFree Kind.num) (number .here)
    omega
  unfold body2 at v
  have eq : inst (body3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here))
      (VariableSubstitution.instantiateFreeTop c) = body3 op r t c := by
    rw [substBody3,Reflection.erase,Reflection.erase]; rfl
  rw [← eq]
  apply (v.allE c).enlarge _ le_rfl
  have a := bodyRank3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  omega

private theorem writeBack {A B : Form F} (ra : formulaRank A ≤ 900) (rb : formulaRank B = 0)
    (t : D Γ ((A.imp B).conj (B.imp A)) (d+6)) (e : D Γ B 0) :
    D Γ A (d+8) := by
  apply (t.right.mp e).enlarge
  · have lo : 4096 ≤ cap := by decide
    simp only [formulaRank]; omega
  · omega

theorem sumFromClosed (law : Ref Γ (statement .add F)) (c r : Num F)
    (g : Good Γ (nu c) d) (a : Good Γ (nu r) d) (g' : Good Γ (nu (plus c r)) d) :
    D Γ (sum c r (plus c r)) (d+8) := by
  have t := instantiateAt (d:=d) law c r (plus c r)
  unfold body3 at t
  have e : D Γ (.equal (plus c r) (plus c r)) 0 := ⟨.eqRefl _, Nat.zero_le _, le_rfl⟩
  refine writeBack (graphRank .add c r (nu (plus c r))) rfl ?_ e
  exact (((t.mp g).mp a).mp g').enlarge (by simp) (by omega)

/-- The addition witness in the update is supplied by specialization at
    the previous product and the fixed multiplicand. -/
theorem advanceBySum (law : Fact Γ advanceF d) (add : Ref Γ (statement .add F)) (r t c : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu t) d) (g : Good Γ (nu c) d)
    (b' : Good Γ (nu (succ t)) d) (g' : Good Γ (nu (plus c r)) d)
    (bt : D Γ (successor (nu t) (nu (succ t))) d)
    (p : D Γ (product r t c) d) :
    D Γ (product r (succ t) (plus c r)) (d+21) := by
  have k := Nat.le_add_right d 8
  exact getAdvance (law.enlarge le_rfl k) r t c (a.enlarge le_rfl k) (b.enlarge le_rfl k)
    (g.enlarge le_rfl k) (b'.enlarge le_rfl k) (g'.enlarge le_rfl k)
    (bt.enlarge le_rfl k) (sumFromClosed add c r g a g') (p.enlarge le_rfl k)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
