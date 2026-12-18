import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

/-! # A represented actual edge gives an entry of the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open RawAccessibleNames (guard)
open Force (K)
open ForcedFinish.Link (quantified both)
open Graph (litRank)
open RawCollect (guardRank)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {e : Nat} {x y z t a b u v w p : Idx F} {g : C F}

open private grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

private theorem forget {P : Form (.raw :: F)}
    (r : formulaRank P ≤ 256)
    (h : D Γ (P.existsFreeTop Kind.raw) d)
    (m : D (P :: liftHyps .raw Γ) (J (up b) (up x) (up y)) k) :
    D Γ (J b x y) (max d (k+3)+1) := by
  have s : D (P :: liftHyps .raw Γ) ((J b x y).weakenFree Kind.raw) k := by
    rw [Compose.weaken,rJ]; exact m
  apply (h.exE (q:=J b x y) s).enlarge _ le_rfl
  have t := rankJ b x y
  simp only [K]
  omega

private theorem raiseRaw (h : D Γ (raw g a x y u v) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (raw (up g) (up a) (up x) (up y) (up u) (up v)) (d+2) := by
  have i := (h.lift .raw).weaken q
  rw [Compose.weaken,rRaw] at i
  exact i

private theorem raiseFunc (h : D Γ (functionalAt g) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (functionalAt (up g)) (d+2) := by
  have i := (h.lift .raw).weaken q
  rw [Compose.weaken,rFunctional] at i
  exact i

private theorem raiseGuard (h : H Γ x d) (q : Form (.raw :: F)) :
    H (q :: liftHyps .raw Γ) (up x) (d+2) :=
  (h.lift .raw).weaken q

private theorem raiseCover (h : D Γ (coverage g a b) d) (q : Form (.raw :: F)) :
    D (q :: liftHyps .raw Γ) (coverage (up g) (up a) (up b)) (d+2) := by
  have i := (h.lift .raw).weaken q
  simp only [Compose.weaken,coverage,rename_forall,rImp,rInside] at i
  exact i

private theorem backCandidate (l : RawSeparate.Laws Γ e) (ed : e ≤ 29000)
    (f : D Γ (functionalAt g) 29000)
    (hx : H Γ x 29000) (hy : H Γ y 29000) (hu : H Γ u 29000)
    (h : D Γ (raw g a x y u v) 29000) (m : D Γ (lit p b) 29000)
    (r : D Γ (candidate g u p) 29000) : D Γ (J b x y) 33000 := by
  let q := rowAt (up g) (up u) .here (up p)
  have j : D (q :: liftHyps .raw Γ) q 0 := (Deduction.hyp .here).enlarge (Nat.zero_le K) le_rfl
  have t := backRow (b:=up b) (w:=.here) ((l.lift .raw).weaken q) (by omega)
    (grow (raiseFunc f q)) (grow (raiseGuard hx q)) (grow (raiseGuard hy q))
    (grow (raiseGuard hu q)) (grow (raiseRaw h q)) (grow ((m.lift .raw).weaken q)) (grow j)
  unfold candidate at r
  exact grow (forget ((rowRank ..).trans (by decide)) r t)

private theorem backInside (l : RawSeparate.Laws Γ e) (ed : e ≤ 28000)
    (f : D Γ (functionalAt g) 28000)
    (hx : H Γ x 28000) (hy : H Γ y 28000) (hu : H Γ u 28000)
    (h : D Γ (raw g a x y u v) 28000) (r : D Γ (inside g u b) 28000) :
    D Γ (J b x y) 34000 := by
  let q := (lit .here (up b)).conj (candidate (up g) (up u) .here)
  have j : D (q :: liftHyps .raw Γ) q 0 := (Deduction.hyp .here).enlarge (Nat.zero_le K) le_rfl
  have k : formulaRank q ≤ 256 := by
    unfold q
    rw [formulaRank,litRank]
    exact max_le (by decide) ((candidateRank ..).trans (by decide))
  obtain ⟨m,i⟩ := splitBoth j k
  have t := backCandidate ((l.lift .raw).weaken q) (by omega)
    (grow (raiseFunc f q)) (grow (raiseGuard hx q)) (grow (raiseGuard hy q))
    (grow (raiseGuard hu q)) (grow (raiseRaw h q)) (grow m) (grow i)
  unfold inside at r
  exact grow (forget k r t)

theorem coverAt (c : D Γ (coverage g a b) d) (u : Idx F) :
    D Γ ((lit u a).imp (inside g u b)) (d+1) := by
  unfold coverage at c
  have t := c.allE (nm u)
  rw [atRaw,rImp,rInside] at t
  apply t.enlarge _ le_rfl
  have r := insideRank (up g) .here (up b)
  simp only [formulaRank,litRank,K]; omega

private theorem backRaw (l : RawSeparate.Laws Γ e) (ed : e ≤ 27000)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (ga : Deduction Γ (guard (nm a)) 100 84)
    (c : D Γ (coverage g a b) 27000) (f : D Γ (functionalAt g) 27000)
    (hx : H Γ x 27000) (hy : H Γ y 27000) (r : Ref Γ (raw g a x y u v)) :
    D Γ (J b x y) 35000 := by
  have h := Deduction.hyp r
  have m : Deduction Γ (lit u a) 100 1 := by
    apply h.left.enlarge _ le_rfl
    have k := rankRaw g a x y u v
    unfold raw at k
    rw [formulaRank,litRank]; omega
  have hu := RawUnion.childGuard small short ga m
  have p := (coverAt c u).mp m
  have t := backInside l (by omega) (grow f) (grow hx) (grow hy)
    (hu.enlarge (by decide) (by decide)) (h.enlarge (by decide) (by decide))
    (p.enlarge (by decide) (by decide))
  exact grow t

private theorem backTarget (l : RawSeparate.Laws Γ e) (ed : e ≤ 26000)
    (small : F.length ≤ 17) (short : Γ.length ≤ 17)
    (ga : Deduction Γ (guard (nm a)) 100 82)
    (c : D Γ (coverage g a b) 26000) (f : D Γ (functionalAt g) 26000)
    (hx : H Γ x 26000) (hy : H Γ y 26000) (h : D Γ (target g a x y u) 26000) :
    D Γ (J b x y) 40000 := by
  let q := raw (up g) (up a) (up x) (up y) (up u) .here
  have m : Ref (q :: liftHyps .raw Γ) q := .here
  have t := backRaw (g:=up g) (a:=up a) (b:=up b) (x:=up x) (y:=up y)
    (u:=up u) (v:=.here) ((l.lift .raw).weaken q) (by omega)
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    ((ga.lift .raw).weaken q) (grow (raiseCover c q)) (grow (raiseFunc f q))
    (grow (raiseGuard hx q)) (grow (raiseGuard hy q)) m
  unfold target at h
  exact grow (forget ((rankRaw ..).trans (by decide)) h t)

theorem back (l : RawSeparate.Laws Γ e) (ed : e ≤ 25000)
    (small : F.length ≤ 16) (short : Γ.length ≤ 16)
    (ga : Deduction Γ (guard (nm a)) 100 80)
    (c : D Γ (coverage g a b) 25000) (f : D Γ (functionalAt g) 25000)
    (hx : H Γ x 25000) (hy : H Γ y 25000) (h : D Γ (stored g a x y) 25000) :
    D Γ (J b x y) 50000 := by
  let q := target (up g) (up a) (up x) (up y) .here
  have m : D (q :: liftHyps .raw Γ) q 26000 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := backTarget (g:=up g) (a:=up a) (b:=up b) (x:=up x) (y:=up y)
    (u:=.here) ((l.lift .raw).weaken q) (by omega)
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    ((ga.lift .raw).weaken q) (grow (raiseCover c q)) (grow (raiseFunc f q))
    (grow (raiseGuard hx q)) (grow (raiseGuard hy q)) m
  unfold stored at h
  exact grow (forget ((rankTarget ..).trans (by decide)) h t)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
