import Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalBridge
import Q5Bounds.Q5.Lower.Frontend.CodeRankGround

/-! # A raw unordered pair of two accessible names

Choose the pair from the first standard graph test. Its literal members
are the two given names, so the hereditary guard is preserved. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Pairing
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private CodeInduction.Quot.upair CodeInduction.Quot.choose CodeInduction.Quot.usePair
  CodeInduction.Quot.first CodeInduction.Quot.second CodeInduction.Quot.refl
  CodeInduction.Quot.fwd CodeInduction.Quot.sym CodeInduction.Quot.raisePair
  CodeInduction.Quot.raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

abbrev Id (F : Ctx) := Variable F Kind.raw
variable {F : Ctx} {Γ : Assumptions F} {x y z u t : Id F}
abbrev obj (x : Id F) : Raw F := .fvar x
abbrev up (x : Id F) : Id (.raw :: F) := .there x
abbrev equal (x y : Id F) : Form F := .equal (obj x) (obj y)
abbrev literal (x y : Id F) := member (obj x) (obj y)
abbrev belongsTo (x y : Id F) := quotientMember (obj x) (obj y)
abbrev same (x y : Id F) := nameEquality (obj x) (obj y)
abbrev live (x : Id F) := guard (obj x)
abbrev data (x y z : Id F) := CodeInduction.Quot.upair x y z
abbrev fresh (x y : Id F) := data (up x) (up y) .here

theorem choose (x y : Id F) (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 112) :
    Deduction Γ ((fresh x y).existsFreeTop Kind.raw) 5961 114 :=
  CodeInduction.Quot.choose x y h

theorem raisePair (i : Ref Γ (data x y z)) :
    Nonempty (Ref (liftHyps .raw Γ) (data (up x) (up y) (up z))) :=
  ⟨CodeInduction.Quot.raisePair i⟩

theorem split (i : Ref Γ (data x y z)) (h : Ref Γ (literal t z)) :
    Deduction Γ ((equal t x).disj (equal t y)) 8 3 := by
  apply ((CodeInduction.Quot.fwd (CodeInduction.Quot.usePair i t)).mp (.hyp h)).enlarge
    <;> exact of_decide_eq_true rfl

theorem left (i : Ref Γ (data x y z)) : Deduction Γ (literal x z) 8 3 := by
  apply ((CodeInduction.Quot.usePair i x).backward.mp
    (CodeInduction.Quot.first y (CodeInduction.Quot.refl x))).enlarge
    <;> exact of_decide_eq_true rfl

theorem right (i : Ref Γ (data x y z)) : Deduction Γ (literal y z) 8 3 := by
  apply ((CodeInduction.Quot.usePair i y).backward.mp
    (CodeInduction.Quot.second x (CodeInduction.Quot.refl y))).enlarge
    <;> exact of_decide_eq_true rfl

private theorem liveAt (e : Ref Γ (equal t x)) (h : Ref Γ (live x)) :
    Deduction Γ (live t) 32 5 := by
  have sym := CodeInduction.Quot.sym (Deduction.hyp e)
  apply (sym.eqSubstBound (guard (top : Raw (.raw :: F))).abstractFreeTop
    (Deduction.hyp h)).enlarge <;> exact of_decide_eq_true rfl

private theorem memberLive (i : Ref Γ (data x y z)) (h : Ref Γ (literal t z))
    (a : Ref Γ (live x)) (b : Ref Γ (live y)) :
    Deduction Γ (live t) 100 18 := by
  obtain ⟨w,wr,wh⟩ := split i h
  obtain ⟨l,lr,lh⟩ := liveAt (t:=t) .here (.there a)
  obtain ⟨r,rr,rh⟩ := liveAt (t:=t) .here (.there b)
  refine ⟨w.orE l r,?_,?_⟩
  · simp only [orE,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | exact of_decide_eq_true rfl | omega
  · simp only [orE,height]
    omega

theorem pairLive (x y : Id F) (a : Ref Γ (live x)) (b : Ref Γ (live y)) :
    Deduction (fresh x y :: liftHyps .raw Γ) (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let Δ := fresh x y :: liftHyps .raw Γ
  have i : Ref Δ (data (up x) (up y) .here) := .here
  obtain ⟨j⟩ := raisePair i
  have l : Ref Δ (live (up x)) := .there (CodeInduction.Quot.raiseRef a)
  have r : Ref Δ (live (up y)) := .there (CodeInduction.Quot.raiseRef b)
  have p := memberLive (.there j) (.here (p:=literal .here (up (.here : Id (.raw :: F)))))
    (.there (CodeInduction.Quot.raiseRef l)) (.there (CodeInduction.Quot.raiseRef r))
  apply p.intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Pairing
end
