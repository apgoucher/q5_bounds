import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexInside

/-! # From literal transitivity of the first section to transitivity on the quotient -/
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

open Compose (atRaw rIff rConj)
open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private Stored.readMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private Stored.stepA Stored.sectionRule from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
open private Index.through Index.sends Index.sectionLaw from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexInside
open private Index.keepGraph from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
open Stored (transitiveA xSlot twice)
open Q5Bounds.Theory (transitiveFormula)

namespace DC
variable {r : Idx F}

/-- The order tests have passed through the graph and the section declarations.
There are still enough steps available to use the literal descent rule. -/
private theorem closeFirst (h : Deduction Γ (Stored.sectionRule a r) 100 2)
    (o : RawUnion.OrderTests Γ 114) (small : F.length ≤ 18) (short : Γ.length ≤ 18) :
    Deduction Γ (transitiveA a) 6000 154 := by
  let i := lit (xSlot F) (twice a)
  let j := lit .here (xSlot F)
  let Δ := j :: i :: liftHyps .raw (liftHyps .raw Γ)
  have v : Deduction Δ (Stored.sectionRule (twice a) (twice r)) 100 10 := by
    have w := (((h.lift .raw).lift .raw).weaken i).weaken j
    rw [Stored.sectionRule,weaken_forall,weaken_forall] at w
    exact w.enlarge le_rfl (by decide)
  have m := (o.lift.lift.weaken i).weaken j
  have y : RawUnion.OrderTests Δ 123 :=
    ⟨m.down.enlarge le_rfl (by decide),m.trans.enlarge le_rfl (by decide)⟩
  have z := Stored.stepA (t:=.here) (u:=xSlot F) v y (by simp only [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply z.intro.intro.allI.allI.enlarge _ le_rfl
  simp only [i,j,formulaRank,formulaRank_all,Graph.litRank]; decide

private theorem pass (h : D Γ (transitiveA a) 300) (l : D Γ (lit x a) 24) :
    D Γ (Index.sends x a) 900 := by
  have u := h.lift .raw
  rw [Compose.weaken,Stored.rTransitiveA,transitiveA] at u
  have i := u.allE (nm (up x))
  rw [atRaw,rename_forall] at i
  have k : D (liftHyps .raw Γ)
      ((lit (up x) (up a)).imp ((lit .here (up x)).imp (lit .here (up a)))) 304 := by
    have j := i.allE top
    rw [atRaw] at j
    exact j.enlarge (of_decide_eq_true rfl) (by decide)
  exact (k.mp (l.lift .raw)).allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem descend (s : D Γ (sectionAt a c) 400) (o : D Γ (transitiveA a) 200)
    (e : RawSeparate.Laws Γ 16000) (hx : H Γ x 20) (hy : H Γ y 20)
    (m : D Γ (mem x a) 10) (l : D Γ (mem y x) 0) :
    D Γ (mem y a) 30050 := by
  rw [memOpen] at m
  let P := pick x a
  let Δ := P :: liftHyps .raw Γ
  have row : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨raw,eq⟩ := Stored.splitBoth row ((pickRank ..).trans (by decide))
  have v := (s.lift .raw).weaken P
  rw [Compose.weaken,rSection] at v
  have t := (o.lift .raw).weaken P
  rw [Compose.weaken,Stored.rTransitiveA] at t
  have live : H Δ .here 520 := by
    have u := (fwd (Index.sectionLaw (Stored.grow v) .here)).mp raw
    have low (i j : Idx (.raw :: F)) : formulaRank (lower i j) = 0 := rfl
    apply u.right.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low,Graph.litRank,K]; omega
  have old := (l.lift .raw).weaken P
  rw [Quot.moveMem] at old
  have z := Stored.moveContainer (x:=up x) (u:=.here) (z:=up y) (d:=30000) ((e.lift .raw).weaken P) (by decide)
    (Stored.grow ((hx.lift .raw).weaken P)) (Stored.grow live)
    (Stored.grow ((hy.lift .raw).weaken P)) (Stored.grow eq) (Stored.grow old)
  have h : D Δ ((mem y a).weakenFree Kind.raw) 30023 := by
    rw [Quot.moveMem]
    exact Index.through (pass (Stored.grow t) (Stored.grow raw)) z
  apply (m.exE (b:=P) (q:=mem y a) h).enlarge _ (by decide)
  have i := memRank y a
  have j : formulaRank P ≤ 18 := pickRank _ _
  unfold K; omega

private theorem onQuotient (s : D Γ (sectionAt a c) 100) (o : D Γ (transitiveA a) 154)
    (e : RawSeparate.Laws Γ 14146) :
    D Γ (atGraph a (transitiveFormula 0)) 30100 := by
  let P := mem .here (up a)
  let Q := mem .here (xSlot F)
  let Δ := P :: guard top :: liftHyps .raw Γ
  let Ξ := Q :: guard top :: liftHyps .raw Δ
  have v := ((s.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,rSection] at v
  have v' := ((v.lift .raw).weaken (guard top)).weaken Q
  rw [Compose.weaken,rSection] at v'
  have z := ((o.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,Stored.rTransitiveA] at z
  have z' := ((z.lift .raw).weaken (guard top)).weaken Q
  rw [Compose.weaken,Stored.rTransitiveA] at z'
  have l := (((((e.lift .raw).weaken (guard top)).weaken P).lift .raw).weaken (guard top)).weaken Q
  have hx : H Δ .here 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have hy : H Ξ .here 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have p : D Δ (mem .here (up a)) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have m := ((p.lift .raw).weaken (guard top)).weaken Q
  rw [Quot.moveMem] at m
  have t := descend (x:=xSlot F) (y:=.here) (Stored.grow v') (Stored.grow z')
    (fun q h => (l q h).enlarge le_rfl (by decide))
    (Stored.grow (((hx.lift .raw).weaken (guard top)).weaken Q)) (Stored.grow hy)
    (Stored.grow m) ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  change D Γ (ambient (transitiveFormula (0 : Fin 1)) (nm ∘ (fun _ => a))) _
  rw [transitiveFormula,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readAll,
    Stored.readImp,Stored.readMember,Stored.readMember]
  apply t.intro.intro.allI.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := memRank (.here : Idx (.raw :: .raw :: F)) (xSlot F)
  have k := memRank (.here : Idx (.raw :: .raw :: F)) (VariableRenaming.weaken .raw (VariableRenaming.weaken .raw a))
  simp only [P,Q,formulaRank,formulaRank_all,guardRank,K]; omega

private theorem middleTrans : D middle (atGraph .here (transitiveFormula 0)) 30100 := by
  have l := (setupInputs.push .raw (roster classKey .here)).push .raw first
  have m : Deduction middle first 0 0 := .hyp .here
  have s : Deduction middle (sectionAt .here (up (up (up initialP)))) 100 2 :=
    m.right.enlarge (by decide +kernel) (by decide)
  have t := closeFirst (Γ:=middle) (a:=.here) (r:=up (up (up initialP))) s l.order
    (by decide +kernel) (by decide +kernel)
  exact onQuotient (s.enlarge (by decide) (by decide)) (t.enlarge (by decide) le_rfl) l.laws

theorem firstTrans : D scope
    (ambient (transitiveFormula (0 : Fin 1)) (fun _ => nm (arrive L))) (2^253+2^240) := by
  have u := Index.keepGraph (P:=second) middleTrans
  have v := Index.keepGraph (P:=Third.law) u
  have w := Index.keepGraph (P:=ranked (up L)) v
  exact Stored.grow (Index.keepGraph (P:=ranked (up Third.Y)) w)

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
