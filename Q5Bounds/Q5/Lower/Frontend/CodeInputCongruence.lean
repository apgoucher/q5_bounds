import Q5Bounds.Q5.Lower.Frontend.CodeOrderEquality
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveChoice

/-! # Closing the four ground equality laws at the verifier input

The pair test is available before any condition or forcing name is chosen.
Equality in these formulas means bisimilarity of raw names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Input
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
open Source.Forcing.Realize.Critical
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open CodeInduction.Quot
open CodeInduction.Quot.Input (add pairsAdd pairsAtContext)
open private CodeInduction.Quot.Input.introAll from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open CodeInduction.Quot.Merge (pairs)

private def eqv (x y : CodeInduction.Quot.R F) := nameEquality (nm x) (nm y)
private def univ (p : Form (.raw :: F)) : Form F :=
  ((guard top).imp p).forallFreeTop Kind.raw

private theorem guardRank (F : Ctx) :
    formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl

private theorem refl (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (eqv .here .here)) 16000 14140 := by
  have e := Diagonal.reflexive (Γ:=add Γ) .here (by rw [List.length_cons]; omega)
    (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega)
    ((pairsAdd p).enlarge le_rfl (by decide))
  rw [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll e).enlarge
  · have := epRank (F:=.raw::F) .here .here
    simp only [formulaRank,guardRank]; omega
  · decide

private theorem symm (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ ((eqv (.there .here) .here).imp
      (eqv .here (.there .here))))) 16000 14140 := by
  let x : CodeInduction.Quot.R (.raw :: .raw :: F) := .there .here
  have e : Deduction (ep x .here :: add (add Γ)) (ep .here x) 16000 1730 :=
    Move.swap (((pairsAdd (pairsAdd p)).weaken _).enlarge le_rfl (by decide))
      (by simp only [List.length_cons]; omega)
      (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega) .here
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll e.intro)).enlarge
  · have a := epRank x .here
    have b := epRank .here x
    simp only [formulaRank_all,formulaRank,guardRank]; omega
  · decide

private theorem trans (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ (univ
      ((eqv (.there (.there .here)) (.there .here)).imp
        ((eqv (.there .here) .here).imp (eqv (.there (.there .here)) .here))))))
        16000 14140 := by
  let x : CodeInduction.Quot.R (.raw :: .raw :: .raw :: F) := .there (.there .here)
  let y : CodeInduction.Quot.R (.raw :: .raw :: .raw :: F) := .there .here
  have e := Compose.transitive (Γ:=add (add (add Γ))) x y .here
    (by simp only [List.length_cons]; omega)
    (by simp only [add,liftHyps,List.length_map,List.length_cons]; omega)
    ((pairsAdd (pairsAdd (pairsAdd p))).enlarge le_rfl (by decide))
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll e))).enlarge
  · have a := epRank x y
    have b := epRank y .here
    have c := epRank x .here
    simp only [composition,formulaRank_all,formulaRank,guardRank]; omega
  · decide

private theorem congruent {x x' y y' : CodeInduction.Quot.R F} (p : pairs Γ 119)
    (small : F.length ≤ 72) (short : Γ.length ≤ 72)
    (h : Ref Γ (ep x x')) (e : Ref Γ (ep y y')) (m : Ref Γ (mem x y)) :
    Deduction Γ (mem x' y') 16000 14112 := by
  have r := Move.swap (p.enlarge le_rfl (by decide)) (by omega) (by omega) h
  have s := Move.container (p.enlarge le_rfl (by decide)) (by omega) (by omega) e m
  have t := Compose.transitive (Γ:=pick x y' :: liftHyps .raw Γ)
    (.there x') (.there x) .here
    (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map,List.length_cons]; omega)
    (((Compose.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  exact viaMember (t.enlarge le_rfl (by decide)) (r.enlarge le_rfl (by decide)) s

private theorem member (p : pairs Γ 108) (small : F.length ≤ 60) (short : Γ.length ≤ 60) :
    Deduction Γ (univ (univ (univ (univ
      ((eqv (.there (.there (.there .here))) (.there (.there .here))).imp
        ((eqv (.there .here) .here).imp
          ((mem (.there (.there (.there .here))) (.there .here)).imp
            (mem (.there (.there .here)) .here)))))))) 16000 14140 := by
  let T := Kind.raw :: Kind.raw :: Kind.raw :: Kind.raw :: F
  let x : CodeInduction.Quot.R T := .there (.there (.there .here))
  let x' : CodeInduction.Quot.R T := .there (.there .here)
  let y : CodeInduction.Quot.R T := .there .here
  let Δ := mem x y :: ep y .here :: ep x x' :: add (add (add (add Γ)))
  have q : pairs Δ 119 :=
    ((((pairsAdd (pairsAdd (pairsAdd (pairsAdd p)))).weaken _).weaken _).weaken _)
  have u := congruent (x:=x) (x':=x') (y:=y) (y':=.here) q
    (by simp only [T,List.length_cons]; omega)
    (by simp only [Δ,add,liftHyps,List.length_map,List.length_cons]; omega)
    (.there (.there .here)) (.there .here) .here
  unfold Δ at u
  simp only [univ,eqv,Move.eqAt]
  apply (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll u.intro.intro.intro)))).enlarge
  · have a := epRank x x'
    have b := epRank y .here
    have c := memRank x y
    have d := memRank x' .here
    simp only [formulaRank_all,formulaRank,guardRank,T] at *
    omega
  · decide

theorem eqReflAtSetup : Deduction start (Line.read eqRefl Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqRefl) (refl pairsAtContext (by decide) (by decide))

theorem eqSymmAtSetup : Deduction start (Line.read eqSymm Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqSymm) (symm pairsAtContext (by decide) (by decide))

theorem eqTransAtSetup : Deduction start (Line.read eqTrans Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqTrans) (trans pairsAtContext (by decide) (by decide))

theorem eqMemAtSetup : Deduction start (Line.read eqMem Fin.elim0) 16000 14150 :=
  Local.Vacant.closedAtSetup (p:=eqMem) (member pairsAtContext (by decide) (by decide))

end Q5Bounds.Frontend.SetProof.Order.Input

namespace Q5Bounds.Frontend.SetProof
open LaverWA0 SetProof.Order SetProof.Order.Input
variable {Ω : List (HF.Formula 1)}

def withEquality (Ω : List (HF.Formula 1)) :=
  closedAtInput eqRefl :: closedAtInput eqSymm :: closedAtInput eqTrans ::
    closedAtInput eqMem :: Ω

theorem Background.withEquality (b : Background Ω) : Background (SetProof.withEquality Ω) := by
  have m := b.consClosed eqMemAtSetup (by decide) (by decide)
  have t := m.consClosed eqTransAtSetup (by decide) (by decide)
  have s := t.consClosed eqSymmAtSetup (by decide) (by decide)
  exact s.consClosed eqReflAtSetup (by decide) (by decide)

theorem equalityAtInput (Ω : List (HF.Formula 1)) : Order.Equality (withEquality Ω) :=
  ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.tail _ (.head _)))⟩

end Q5Bounds.Frontend.SetProof
end
