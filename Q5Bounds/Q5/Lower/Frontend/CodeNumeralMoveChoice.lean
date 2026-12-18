import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveQuot

/-! # Moving the new-member alternative of a successor -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot.Move
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph (up litRank epOpen)
open Merge (pairs flow matchBoth track witness flowRank bothRank witRank)
variable {F : Ctx} {Γ : Assumptions F} {x y u : R F}

open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link.Accept
open private ForcedFinish.Link.Accept.Rep.fill_eq
  from Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge

private def pickOne (u x : R F) := ((mem u x).imp .falsum).imp (ep u x)

private theorem pickRank' (u x : R F) : formulaRank (pickOne u x) ≤ 64 := by
  have a := memRank u x
  have b := epRank u x
  simp only [pickOne,formulaRank]
  omega

private theorem send (u : R F) (p : pairs Γ 120) (small : F.length ≤ 76)
    (short : Γ.length ≤ 76) (h : Ref Γ (ep x y)) :
    Deduction Γ ((pickOne u x).imp (pickOne u y)) 16000 14120 := by
  let a := pickOne u x
  let b := (mem u y).imp .falsum
  let Δ := b :: a :: Γ
  have inc : Deduction (mem u x :: Δ) (mem u y) 16000 14100 :=
    container ((((p.weaken a).weaken b).weaken _).enlarge le_rfl (by decide))
      (by omega) (by simp only [Δ,List.length_cons]; omega)
      (.there (.there (.there h))) .here
  have no := (((Deduction.hyp (.there .here) :
    Deduction (mem u x :: Δ) b 0 0)).mp inc).intro
  have hx := (Deduction.hyp (p:=a) (Γ:=Δ) (.there .here)).mp no
  have c := Compose.transitive (Γ:=Δ) u x y (by omega)
    (by simp only [Δ,List.length_cons]; omega)
    (((p.weaken a).weaken b).enlarge le_rfl (by decide))
  have t := (c.mp hx).mp (Deduction.hyp (.there (.there h)))
  apply t.intro.intro.enlarge
  · have a₁ := memRank u x
    have b₁ := memRank u y
    have c₁ := epRank u y
    have d₁ := pickRank' u x
    simp only [a,b,formulaRank]; omega
  · decide

def alt (u x : Raw F) : Form F :=
  ((quotientMember u x).imp .falsum).imp (nameEquality u x)

def swapAlt (u x y : Raw F) : Form F :=
  (nameEquality x y).imp (((alt u x).imp (alt u y)).conj ((alt u y).imp (alt u x)))

theorem altRank (u x : Raw F) : formulaRank (alt u x) ≤ 64 := by
  have a := Rep.qrank u x
  have b := Rep.erank u x
  simp only [alt,formulaRank]; omega

theorem swapRank (u x y : Raw F) : formulaRank (swapAlt u x y) ≤ 80 := by
  have a := Rep.erank x y
  have b := altRank u x
  have c := altRank u y
  simp only [swapAlt,formulaRank]; omega

theorem eqAt (u x : R F) : nameEquality (nm u) (nm x) = ep u x :=
  ForcedFinish.Link.Accept.Rep.fill_eq ..

private theorem altAt (u x : R F) : alt (nm u) (nm x) = pickOne u x := by
  rw [alt,eqAt]
  rfl

theorem atVars (u x y : R F) (p : pairs Γ 110) (small : F.length ≤ 72)
    (short : Γ.length ≤ 72) :
    Deduction Γ (swapAlt (nm u) (nm x) (nm y)) 16000 14140 := by
  rw [swapAlt,eqAt,altAt,altAt]
  let Δ := ep x y :: Γ
  have l := send (Γ:=Δ) (x:=x) (y:=y) u ((p.weaken _).enlarge le_rfl (by decide))
    (by omega) (by rw [List.length_cons]; omega) .here
  have rev := swap (Γ:=Δ) (x:=x) (y:=y) ((p.weaken _).enlarge le_rfl (by decide))
    (by omega) (by rw [List.length_cons]; omega) .here
  have r := send (Γ:=ep y x :: Δ) (x:=y) (y:=x) u (((p.weaken _).weaken _).enlarge
    le_rfl (by decide)) (by omega) (by simp only [Δ,List.length_cons]; omega) .here
  apply (l.andI (rev.cut r)).intro.enlarge
  · have a := pickRank' u x
    have b := pickRank' u y
    have c := epRank x y
    have d := epRank y x
    simp only [formulaRank]; omega
  · decide

private theorem atValue (u x : R F) (y : Raw F) :
    (swapAlt (nm (up u)) (nm (up x)) top).instantiateFreeTop y =
      swapAlt (nm u) (nm x) y := by
  let σ : Actual (.raw :: F) F := VariableSubstitution.instantiateFreeTop y
  have a : inst (alt (nm (up u)) (nm (up x))) σ = alt (nm u) (nm x) :=
    congrArg₂ Formula.imp
      (congrArg₂ Formula.imp (subst_quotientMember (nm (up u)) (nm (up x)) σ) rfl)
      (subst_nameEquality (nm (up u)) (nm (up x)) σ)
  have b : inst (alt (nm (up u)) top) σ = alt (nm u) y :=
    congrArg₂ Formula.imp
      (congrArg₂ Formula.imp (subst_quotientMember (nm (up u)) top σ) rfl)
      (subst_nameEquality (nm (up u)) top σ)
  exact congrArg₂ Formula.imp (subst_nameEquality (nm (up x)) top σ)
    (congrArg₂ Formula.conj (congrArg₂ Formula.imp a b) (congrArg₂ Formula.imp b a))

private theorem applied (u x : R F) (y : Raw F) (p : pairs Γ 100)
    (small : F.length ≤ 70) (short : Γ.length ≤ 70) :
    Deduction Γ (swapAlt (nm u) (nm x) y) 16000 14150 := by
  have t := atVars (up u) (up x) .here ((Merge.liftPairs .raw p).enlarge le_rfl (by decide))
    (by rw [List.length_cons]; omega) (by simp only [liftHyps,List.length_map]; omega)
  have h := t.allI.allE y
  rw [show nm (.here : R (.raw :: F)) = top from rfl, atValue] at h
  apply h.enlarge
  · have := swapRank (nm (up u)) (nm (up x)) top
    omega
  · decide

theorem atTerm (u x : R F) (y : Raw F) (p : pairs Γ 138)
    (small : F.length ≤ 68) (short : Γ.length ≤ 68) :
    Deduction Γ (swapAlt (nm u) (nm x) y) 16000 14160 := by
  let a : Form F := .fromSentence RawRelationCodes.unorderedPairs
  have r : formulaRank a ≤ 1024 := by cases F <;> exact of_decide_eq_true rfl
  have t := applied (Γ:=a :: Γ) u x y
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
    (by omega) (by rw [List.length_cons]; omega)
  have b := swapRank (nm u) (nm x) y
  apply (p.cut t).enlarge
  · change max 5961 (max 16000 (formulaRank (a.imp (swapAlt (nm u) (nm x) y)))) ≤ 16000
    rw [formulaRank]; omega
  · decide

end Q5Bounds.Frontend.CodeInduction.Quot.Move
end
