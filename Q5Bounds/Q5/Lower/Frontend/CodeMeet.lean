import Q5Bounds.Q5.Lower.Frontend.CodeMeetPoint

/-! # Binary intersection of two hereditary names

The declared class uses literal membership in the first set
and quotient membership in the second. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawMeet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open CodeInduction.Quot.Input (add pairsAdd pairsAtContext)
open Local.RankStep (B)
open ForcedFinish.Link (both quantified)
open RawUnion (pairIntro freshWitness takePick eqOfPick litOfPick childGuard)
open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

abbrev rhs := both (mem z leftSet) (mem z rightSet)
abbrev lhs := mem z cutSet
abbrev reps (Y : I Subjects) (P : Form Subjects) :=
  Quot.pick z Y :: liftHyps .raw (P :: subject)

theorem nextAt (Y : I Subjects) (P : Form Subjects) :
    Deduction (reps Y P) (point .here (up leftSet) (up rightSet) (up cutSet)) 100 10 := by
  apply ((Local.Owner.opened (atSubject.weaken P)).weaken (Quot.pick z Y)).enlarge
    <;> decide +kernel

theorem nextPairs (Y : I Subjects) (P : Form Subjects) : Merge.pairs (reps Y P) 119 :=
  (Merge.liftPairs .raw (pairScope.weaken P)).weaken _

theorem forward : Deduction subject (lhs.imp rhs) 32768 14021 := by
  let Γ := reps cutSet lhs
  have i : Ref Γ ((lit .here (up cutSet)).conj (ep (up z) .here)) := .here
  have k := toPoint (nextAt cutSet lhs) (litOfPick i)
  have e := eqOfPick i
  have m : Deduction Γ (mem (up z) (up leftSet)) 16000 23 :=
    Quot.put (k.left.enlarge (by decide +kernel) (by decide)) (e.enlarge (by decide) (by decide))
  have r := moveAt (Γ:=Γ) (x:=up z) (y:=.here) (c:=up rightSet)
    ((nextPairs cutSet lhs).enlarge le_rfl (by decide)) (by decide) (by decide)
    (e.enlarge (by decide) (by decide)) (k.right.enlarge (by decide +kernel) (by decide))
  have ans : Deduction Γ (rhs.weakenFree Kind.raw) 32768 14016 := by
    change Deduction Γ (both ((mem z leftSet).weakenFree Kind.raw)
      ((mem z rightSet).weakenFree Kind.raw)) _ _
    rw [Quot.moveMem,Quot.moveMem]
    exact pairIntro ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
      (m.enlarge (by decide) (by decide)) (r.enlarge (by decide) le_rfl)
  have out := takePick (u:=rhs) (Γ:=lhs :: subject) (z:=z) (b:=cutSet)
    (by decide +kernel) ((Deduction.hyp .here).enlarge (by decide) (by decide)) ans
  apply out.intro.enlarge <;> decide +kernel

theorem backward : Deduction subject (rhs.imp lhs) 32768 14036 := by
  let Γ := reps leftSet rhs
  have i : Ref Γ ((lit .here (up leftSet)).conj (ep (up z) .here)) := .here
  have e := eqOfPick i
  have h : Deduction (rhs :: subject) rhs 100 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get (by decide +kernel) h
  have old : Deduction Γ (mem (up z) (up rightSet)) 100 10 := by
    rw [← Quot.moveMem]
    exact (r.lift .raw).weaken _
  have p := (nextPairs leftSet rhs).weaken (ep (up z) .here)
  have rev := Move.swap (x:=up z) (y:=.here) (p.enlarge le_rfl (by decide))
    (by decide) (by decide) .here
  have m := moveAt (p.enlarge le_rfl (by decide)) (by decide) (by decide) rev
    ((old.weaken _).enlarge le_rfl (by decide))
  have into : Deduction Γ (mem .here (up rightSet)) 16000 14014 := by
    apply (e.cut m).enlarge <;> decide +kernel
  have w : Deduction Γ (lit .here (up cutSet)) 16000 14017 := by
    apply ((nextAt leftSet rhs).backward.mp ((litOfPick i).andI into)).enlarge <;> decide +kernel
  have ans := Quot.put w (e.enlarge (by decide) (by decide))
  rw [← Quot.moveMem] at ans
  have out := takePick (u:=lhs) (Γ:=rhs :: subject) (z:=z) (b:=leftSet) (d:=14024)
    (by decide +kernel) (l.enlarge (by decide) (by decide)) (ans.enlarge (by decide) (by decide))
  apply out.intro.enlarge <;> decide +kernel

abbrev description : Form (.raw :: B) :=
  ((guard top).imp (both (lhs.imp rhs) (rhs.imp lhs))).forallFreeTop Kind.raw

theorem describe : Deduction scope description 32768 14042 := by
  have p := pairIntro (by decide +kernel) (by decide +kernel)
    (forward.enlarge le_rfl (by decide : 14021 ≤ 14036)) backward
  apply p.intro.allI.enlarge <;> decide +kernel

theorem existsAt : Deduction base (quantified description) 32768 14050 := by
  have p := freshWitness (by decide +kernel) (live.enlarge (by decide) (by decide)) describe
  apply (select.exE (q:=quantified description) p).enlarge <;> decide +kernel

theorem ground : Deduction context
    (GraphKit.ambient Order.Compose.intersection Fin.elim0) 32768 14054 := by
  apply existsAt.intro.allI.intro.allI.enlarge <;> decide +kernel

theorem intersectionAtSetup : Deduction ForcedFinish.start
    (Line.read Order.Compose.intersection Fin.elim0) 32768 14064 :=
  Local.Vacant.closedAtSetup (p:=Order.Compose.intersection) ground

theorem addIntersection {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput Order.Compose.intersection :: Ω) :=
  h.consClosed intersectionAtSetup (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.RawMeet
end
