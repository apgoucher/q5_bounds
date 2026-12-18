import Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectLiteral
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphWide

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private Stored.grow Stored.rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored
open private Stored.sectionRule from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
open SetArithmetic (two)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 2} {r : Idx F}

open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)
open GraphKit (Clause)

/-! Open a graph row to find a literal representative and transfer the two existential formulas. -/

open private Stored.sourceLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare

theorem rAsk (φ : VariableRenaming F G) (P : HF.Formula 2) (x : Idx F) :
    (ask P x).renameFree φ = ask P (φ x) := by
  rw [ask,quantified,rImp,rename_forall,rImp,rImp,rValue]; rfl

theorem rAnswer (φ : VariableRenaming F G) (P : HF.Formula 2) (b x : Idx F) :
    (answer P b x).renameFree φ = answer P (φ b) (φ x) := by
  rw [answer,quantified,rImp,rename_forall,rImp,rImp,both,rImp,rImp,rImp,rImage,rValue]; rfl

theorem Context.row (c : Context Γ P g a b r d) (ed : d ≤ 30)
    (hx : H Γ x 100) (yes : D Γ (ask P x) 1000)
    (r₀ : D Γ (Stored.raw g a x y u v) 0) : D Γ (answer P b x) 50400 := by
  have lt := (splitBoth r₀ ((rankRaw ..).trans (by decide))).1
  have hu := Stored.sourceLive c.graph.m (by omega) (Stored.grow r₀)
  have same := (Stored.rawParts (Stored.grow r₀)).2.2.1
  exact c.switch (by omega) (Stored.grow hx) hu same (Stored.grow lt) yes

theorem Context.ofStored (c : Context Γ P g a b r d) (ed : d ≤ 20)
    (hx : H Γ x 10) (yes : D Γ (ask P x) 10)
    (s : D Γ (stored g a x y) 50050) : D Γ (answer P b x) 50408 := by
  refine useRowWide (P:=answer P b x) (e:=50400) s ((answerRank c.size ..).trans (by decide)) ?_
  have i := inRow yes g a x y
  simp only [Compose.weaken,rAsk] at i
  simp only [Compose.weaken,rAnswer]
  exact Context.row (x:=twice x) (y:=twice y) (u:=xSlot F) (v:=.here)
    ((c.lift.weaken (sourceBody g a x y)).lift.weaken (rowBody g a x y)) (by omega)
    (Stored.grow (inRow hx g a x y)) (Stored.grow i)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)

theorem Context.ofImage (c : Context Γ P g a b r d) (ed : d ≤ 10)
    (hx : H Γ x 0) (yes : D Γ (ask P x) 0)
    (m : D Γ (imageOf b x) 100) : D Γ (answer P b x) 50500 := by
  let q := J (up b) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have h := (c.lift.weaken (guard top)).weaken q
  have i : H Δ (up x) 10 := Stored.grow (((hx.lift .raw).weaken _).weaken _)
  have j : H Δ .here 100 := (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have t := toStored (Stored.grow h.graph.lawProof (by omega)) (Stored.grow i) j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have u : D Δ ((answer P b x).weakenFree Kind.raw) 50408 := by
    have y := ((yes.lift .raw).weaken (guard top)).weaken q
    rw [Compose.weaken,rAsk] at y
    rw [Compose.weaken,rAnswer]
    exact h.ofStored (by omega) i (Stored.grow y) t
  have e : formulaRank q ≤ 150 := rankJ ..
  apply (ForcedFinish.Link.useBlock 1 q (answer P b x) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right e 20) 8).trans (by decide))
    ((Nat.add_le_add_right (answerRank c.size ..) 20).trans (by decide)) m u).enlarge le_rfl (by decide)

/-! Recover the graph clause in its original syntax and discharge the guarded assumptions. -/

open private Clause.slot Clause.reflectLaw from Q5Bounds.Q5.Lower.GraphClauses
open private Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private Stored.guardedForall Stored.fresh Stored.readAll Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

private theorem exactLaw (P : HF.Formula 2) :
    Clause.law (.reflect P) =
      .all (.imp (andF (ex (entry 2 1 0)) (.imp .bot .bot))
        (.imp (ex (rename (two 0 1) P)) (ticket P))) := by
  have a : Fin.cases (0 : Fin 3) (Fin.succ ∘ Clause.slot (k:=1) 1) = two (0 : Fin 3) 1 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  simp only [Clause.law,Clause.reflectLaw,a]
  rfl

private def marked (b x : Idx F) : Form F :=
  both (imageOf b x) (Formula.falsum.imp .falsum)

private theorem readReflect (P : HF.Formula 2) (b : Idx F) :
    atGraph b (Clause.reflect P).law = Stored.guardedForall
      ((marked (up b) .here).imp ((ask P .here).imp (answer P (up b) .here))) := by
  have k : Stored.fresh (fun _ : Fin 1 => b) = two .here (up b) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [atGraph,show (fun _ : Fin 1 => nm b) = nm ∘ (fun _ : Fin 1 => b) from rfl]
  rw [exactLaw,Stored.readAll,k,Stored.readImp,readBoth,Stored.readImp,Stored.readImp,readTicket]
  rw [show (2 : Fin 3) = Fin.succ 1 from rfl,show (1 : Fin 3) = Fin.succ 0 from rfl,
    readDomain,Stored.readExists,Local.ambientRename]
  apply congrArg Stored.guardedForall
  refine congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp ?_ rfl)
  exact congrArg quantified (congrArg (ambient P)
    (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem Context.conclude (c : Context Γ P g a b r 0) :
    D Γ (atGraph b (Clause.reflect P).law) 50600 := by
  let m := marked (up b) .here
  let q := ask P (.here : Idx (.raw::F))
  let Δ := q :: m :: guard top :: liftHyps .raw Γ
  have i := imageRank (up b) .here
  have r₀ : formulaRank m + 16 ≤ K := by
    simp only [m,marked,both,formulaRank,K]; omega
  have z : D Δ m 0 := (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl
  have h := (ForcedFinish.Link.Convert.get r₀ z).1
  have ctx := ((c.lift.weaken (guard top)).weaken m).weaken q
  have v := ctx.ofImage (x:=.here) (by decide)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
    (Stored.grow h)
  rw [readReflect]
  apply v.intro.intro.intro.allI.enlarge _ (by decide)
  have iq : formulaRank q ≤ 2500 := askRank c.size _
  have ia := answerRank c.size (up b) .here
  simp only [formulaRank,guardRank,K]
  unfold K at r₀; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower LaverWA0 Source.Forcing.Realize
open GraphKit (Clause depth failureTest standard)
open Stored (D)

theorem reflectVia {P : HF.Formula 2} (s : depth P ≤ 574)
    (h : failureTest (.imp P .bot) ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.reflect P).law) 50600 :=
  (Reflect.fromDomain s h).conclude

theorem reflectLaw {P : HF.Formula 2} (hc : Clause.reflect P ∈ tests.clauses) :
    D opened (atGraph .here (Clause.reflect P).law) allowance :=
  (reflectVia (P:=P) ((fits.clauses _ hc).1.trans (by decide)) (Critical.inNames hc)).enlarge
    le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
