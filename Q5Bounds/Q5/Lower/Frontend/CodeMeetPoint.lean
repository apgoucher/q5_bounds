import Q5Bounds.Q5.Lower.Frontend.CodeMeetRaw
import Q5Bounds.Q5.Lower.Frontend.CodeUnion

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
open private renameMem from Q5Bounds.Q5.Lower.Frontend.CodeMeetRaw

abbrev scope := claim :: liftHyps .raw base
abbrev subject := add scope
abbrev Subjects : Ctx := .raw :: .raw :: B
abbrev leftSet : I Subjects := up (up (up .here))
abbrev rightSet : I Subjects := up (up .here)
abbrev cutSet : I Subjects := up .here
abbrev z : I Subjects := .here

theorem toPoint {t x y c : I F} (pr : Deduction Γ (point t x y c) 100 10)
    (l : Deduction Γ (lit t c) 100 1) : Deduction Γ (keep t x y) 100 14 := by
  obtain ⟨p,r,h⟩ := pr
  obtain ⟨u,s,k⟩ := l
  refine ⟨p.forward.mp u,?_,?_⟩
  · have m := memRank t y
    have a : formulaRank (lit t x) = 0 := rfl
    have b : formulaRank (lit t c) = 0 := rfl
    rw [Proof.rank,rank_forward]
    simp only [keep,formulaRank,a,b]
    omega
  · rw [height,height_forward]; omega

theorem live : Deduction scope (guard top) 100 84 := by
  let Δ := (lit z cutSet) :: liftHyps .raw scope
  have w : Deduction scope claim 0 0 := .hyp .here
  have h : Deduction Δ (point z leftSet rightSet cutSet) 100 10 := by
    apply ((Local.Owner.opened w).weaken (lit z cutSet)).enlarge <;> decide +kernel
  have i : Deduction Δ (lit z leftSet) 100 15 := by
    have j := toPoint h ((Deduction.hyp .here).enlarge (by decide) (by decide))
    apply j.left.enlarge <;> decide +kernel
  have g : Deduction (lit z leftSet :: Δ) (guard (nm leftSet)) 100 0 :=
    (Deduction.hyp (.there (.there (.there (.there .here))))).enlarge (by decide) le_rfl
  have go := childGuard (w:=z) (by decide) (by decide) g
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have c : Deduction scope (Local.RankStep.guardedChildren B) 100 80 := by
    apply (i.cut go).intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren B :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

theorem pairScope : Merge.pairs subject 116 :=
  pairsAdd ((Merge.liftPairs .raw (pairsAdd (pairsAdd pairsAtContext))).weaken claim)

theorem atSubject : Deduction subject (law leftSet rightSet cutSet) 0 0 := by
  have w : Deduction subject (claim.weakenFree Kind.raw) 0 0 := .hyp (.there .here)
  rw [claim,law,weaken_forall] at w
  have e : (point .here (up (up (up .here) : I (.raw :: B))) (up (up .here)) (up .here)).renameFree
      (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) =
      point .here (up leftSet) (up rightSet) (up cutSet) := by
    refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
    change (mem .here (up (up .here) : I (.raw :: .raw :: B))).renameFree
        (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
    rw [renameMem]
    rfl
  rw [e] at w
  exact w

theorem moveAt {x y c : I F} (p : Merge.pairs Γ 124)
    (sm : F.length ≤ 30) (short : Γ.length ≤ 30)
    (eq : Deduction Γ (ep x y) 16000 1730)
    (m : Deduction Γ (mem y c) 100 20) :
    Deduction Γ (mem x c) 16000 14012 := by
  have t := Compose.transitive (Γ:=Quot.pick y c :: liftHyps .raw Γ)
    (up x) (up y) .here
    (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    (((Compose.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  exact viaMember t (eq.enlarge (by decide) (by decide)) (m.enlarge (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.RawMeet
end
