import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndex
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankTests

/-! # Facts that survive both rank choices
Only the guards and rank computations come from the two new hypotheses.
The graph, its laws and the three section witnesses all come from the
earlier deductions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.putMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain

theorem prior : Prior scope (arrive E) (arrive R) (2^253+110) :=
  ((((Prior.initial.enter first).enter second).enter Third.law).enter (ranked (up L))).enter
    (ranked (up Third.Y))

theorem eqLaws : RawSeparate.Laws scope 20010 :=
  (((lowerScope.lift.weaken Third.law).lift.weaken (ranked (up L))).lift.weaken
      (ranked (up Third.Y))).m.l

private theorem liveThree {x : Idx env} (h : H Early.scope x 200) :
    H scope (arrive x) ceiling :=
  Stored.grow (((((h.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))

theorem hW : H scope (arrive W) ceiling := liveThree liveW
theorem hL : H scope (arrive L) ceiling := liveThree liveL
theorem hY : H scope target ceiling :=
  Stored.grow ((((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))

private theorem readPair {P : Assumptions F} (p q : Form F)
    (hp : formulaRank p ≤ 3000) (hq : formulaRank q ≤ 3000) :
    D (p.conj q :: P) p 10 ∧ D (p.conj q :: P) q 10 := by
  have h : Deduction (p.conj q :: P) (p.conj q) 0 0 := .hyp .here
  constructor
  · apply h.left.enlarge _ (by decide)
    simp only [formulaRank,K]; omega
  · apply h.right.enlarge _ (by decide)
    simp only [formulaRank,K]; omega

theorem readRank {P : Assumptions F} (x : Idx F) :
    H (ranked x :: liftHyps .raw P) .here 10 ∧
    D (ranked x :: liftHyps .raw P) (value .here (up x)) 10 :=
  readPair (P:=liftHyps .raw P) (guard top) (value .here (up x))
    ((guardRank _).le.trans (by decide)) (priceValue ..)

theorem hK : H scope kappa ceiling :=
  Stored.grow ((((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y)))
theorem hT : H scope lambda ceiling :=
  Stored.grow (readRank (P:=leftCtx) (up Third.Y)).1

theorem kL : D scope (value kappa (arrive L)) ceiling := by
  have h := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
  rw [Compose.weaken,value,binaryMap] at h
  exact Stored.grow h
theorem tY : D scope (value lambda target) ceiling :=
  Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2

private theorem keepJ {P : Form (.raw :: F)} (i : D Γ (J e x y) d) :
    D (P :: liftHyps .raw Γ) (J (up e) (up x) (up y)) (d+2) := by
  have k := (i.lift .raw).weaken P
  rw [Compose.weaken,Stored.rJ] at k
  exact k

theorem wr : D scope (J (arrive E) (arrive W) (arrive R)) ceiling :=
  Stored.grow (keepJ (keepJ (keepJ Early.arrow)))
theorem ly : D scope (Stored.J2 (arrive E) (arrive L) target) ceiling :=
  Stored.grow (Stored.keepStep (Stored.keepStep Third.arrow))

theorem yr : D scope (mem target (arrive R)) ceiling := by
  have a : D scope (lit target (arrive R)) 100002 :=
    Stored.grow ((((Third.literal.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))
  have b : H scope target 100000 :=
    Stored.grow ((((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y)))
  exact Stored.grow (Stored.putMember a (Stored.reflexive eqLaws (by decide) b))

private theorem keepFixed {P : Form (.raw :: F)} (i : D Γ (fixedLaw e x) d) :
    D (P :: liftHyps .raw Γ) (fixedLaw (up e) (up x)) (d+2) := by
  have k := (i.lift .raw).weaken P
  rw [Compose.weaken,rFixed] at k
  exact k

theorem fixed : D scope (fixedLaw (arrive E) (arrive L)) ceiling :=
  Stored.grow (keepFixed (keepFixed (keepFixed firstFixed)))

private theorem keepGraph {P : Form (.raw :: F)} {q : HF.Formula 1} (i : D Γ (atGraph x q) d) :
    D (P :: liftHyps .raw Γ) (atGraph (up x) q) (d+2) := (liftAtGraph i).weaken P

theorem saved {q : HF.Formula 1} (i : D opened (atGraph .here q) (2^253+100)) :
    D scope (atGraph (arrive E) q) ceiling :=
  Stored.grow (keepGraph (keepGraph (keepGraph (keepGraph (keepGraph i)))))

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
