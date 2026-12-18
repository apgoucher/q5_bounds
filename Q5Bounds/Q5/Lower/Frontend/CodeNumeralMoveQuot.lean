import Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge

/-! # Transport on the containing side of quotient membership

Matching the literal child gives a bisimulation in either direction.
The class construction for extensionality gives it the required
orientation before composition with the member's certificate.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot.Move
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph (up litRank epOpen)
open Merge (pairs flow matchBoth track witness flowRank bothRank witRank)
variable {F : Ctx} {Γ : Assumptions F} {x y u : R F}

open private Merge.extendPair from Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge
open private moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open Source.Forcing.Realize.Critical.Local.Owner (opened)

private theorem build (p : pairs Γ 140) (small : F.length ≤ 90) (short : Γ.length ≤ 90)
    (m : Deduction Γ (matchBoth x y) 1100 48) : Deduction Γ (ep x y) 16000 1730 := by
  have a : Deduction (matchBoth x y :: Γ) (matchBoth x y) 64 32 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have t := Merge.extendPair ((p.weaken _).enlarge le_rfl (by decide)) a
    (by omega) (by rw [List.length_cons]; omega)
  apply (m.cut t).enlarge
  · have := epRank x y
    simp only [formulaRank,bothRank]; omega
  · decide

theorem swap (p : pairs Γ 136) (small : F.length ≤ 85) (short : Γ.length ≤ 85)
    (h : Ref Γ (ep x y)) : Deduction Γ (ep y x) 16000 1730 := by
  rw [epOpen] at h
  have m := Merge.fromReady (x:=x) (y:=y) h
  apply build (p.enlarge le_rfl (by decide)) (by omega) (by omega)
  apply (m.right.andI m.left).enlarge
  · simp only [formulaRank,flowRank]; decide
  · decide

private theorem toMember (p : pairs Γ 136) (small : F.length ≤ 85) (short : Γ.length ≤ 85)
    (h : Deduction Γ (track u y) 64 60) :
    Deduction Γ (mem u y) 16000 1750 := by
  let b := witness (up u) (up y) .here
  let Δ := b :: liftHyps .raw Γ
  have first : Deduction Δ b 0 0 := .hyp .here
  have cert : Deduction Δ (ep (up u) .here) 16000 1735 := by
    have e := first.right
    have p' := ((Merge.liftPairs .raw p).weaken b).weaken (Merge.either (up u) .here)
    have r := build (p'.enlarge le_rfl (by decide))
      (by rw [List.length_cons]; omega)
      (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
      (Merge.fromEither (a:=up u) (b:=.here) .here)
    apply (e.cut r).enlarge
    · have := epRank (up u) .here
      simp only [formulaRank,litRank,Merge.eitherRank]; omega
    · decide
  have w : Deduction Δ ((mem u y).weakenFree Kind.raw) 16000 1738 := by
    rw [moveMem]
    exact put (first.left.enlarge (by simp only [formulaRank,litRank,Merge.eitherRank]; decide)
      (by decide)) cert
  apply (h.exE (q:=mem u y) (b:=b) w).enlarge
  · have := memRank u y
    rw [show formulaRank b = 18 from witRank ..]
    omega
  · decide

theorem container (p : pairs Γ 130) (small : F.length ≤ 80) (short : Γ.length ≤ 80)
    (h : Ref Γ (ep x y)) (a : Ref Γ (mem u x)) :
    Deduction Γ (mem u y) 16000 14100 := by
  rw [epOpen] at h
  have t := Merge.fromReady (x:=x) (y:=y) h
  let Δ := pick u x :: liftHyps .raw Γ
  have d : Deduction Δ (pick u x) 0 0 := .hyp .here
  have r : Deduction Δ (track .here (up y)) 64 60 := by
    have fn := opened (D:=(lit .here (up x)).imp (track .here (up y))) t.left
    apply ((fn.weaken (pick u x)).mp d.left).enlarge
    · have := epRank (.there u : R (.raw :: F)) .here
      simp only [formulaRank,litRank,flowRank,Merge.trackRank]; omega
    · decide
  have sub := (Merge.liftPairs .raw p).weaken (pick u x)
  have m := toMember (sub.enlarge le_rfl (by decide)) (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega) r
  have w : Deduction Δ ((mem u y).weakenFree Kind.raw) 16000 14012 := by
    rw [moveMem]
    have l := (Compose.liftPairs .raw sub).weaken (pick .here (up y))
    have c := Compose.transitive (up (up u)) (up .here) .here
      (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
      (l.enlarge le_rfl (by decide))
    exact viaMember c (d.right.enlarge
      (by have := epRank (.there u : R (.raw :: F)) .here; simp only [formulaRank,litRank]; omega) (by decide))
      (m.enlarge le_rfl (by decide))
  have b := Deduction.hyp a
  rw [memOpen] at b
  apply (b.exE (q:=mem u y) (b:=pick u x) w).enlarge
  · have := memRank u y
    have := pickRank u x
    omega
  · decide

end Q5Bounds.Frontend.CodeInduction.Quot.Move
end
