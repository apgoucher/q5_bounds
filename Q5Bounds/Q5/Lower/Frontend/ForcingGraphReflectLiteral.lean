import Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflectBase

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

/-! The witness returned below the cutoff belongs to the domain literally. -/

def ask (P : HF.Formula 2) (x : Idx F) : Form F :=
  quantified (value P .here (up x))
def answer (P : HF.Formula 2) (b x : Idx F) : Form F :=
  quantified (both (imageOf (up b) .here) (value P .here (up x)))
def gateway (r b : Idx F) : Form F :=
  ((lower .here (up r)).imp ((guard top).imp
    (imageOf (up b) .here))).forallFreeTop Kind.raw

theorem answerRank (h : depth P ≤ 574) (b x : Idx F) :
    formulaRank (answer P b x) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x)
  have m := imageRank (up b) .here
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]
  omega

theorem askRank (h : depth P ≤ 574) (x : Idx F) :
    formulaRank (ask P x) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x)
  simp only [ask,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem Context.entry (c : Context Γ P g a b r d) (ed : d ≤ 40) : D Γ (gateway r b) 50210 := by
  let q := lower (.here : Idx (.raw :: F)) (up r)
  let Δ := guard top :: q :: liftHyps .raw Γ
  have h := (c.lift.weaken q).weaken (guard top)
  have m : Deduction Δ q 0 0 := .hyp (.there .here)
  have t : Deduction Δ (guard top) 0 0 := .hyp .here
  have u : D Δ (lit .here (up a)) 200 := by
    apply ((h.describe (by omega) .here).backward.mp (m.andI t)).enlarge _ (by decide)
    simp only [q,formulaRank,guardRank,litRank,lowerRank,K]; omega
  have y : H Δ .here 100 := t.enlarge (by decide) (by decide)
  have e := reflexive (d:=29000) h.graph.m.l (by omega) (Stored.grow y)
  have out := literalImage (z:=.here) (t:=.here) h.graph (by omega)
    (Stored.grow y) (Stored.grow u) (Stored.grow e)
  apply out.intro.intro.allI.enlarge _ (by decide)
  have i := imageRank (up b) .here
  simp only [formulaRank,q,guardRank,lowerRank,K]
  omega

theorem Context.atLiteral (c : Context Γ P g a b r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) (yes : D Γ (ask P x) 40000) :
    D Γ (answer P b x) 50300 := by
  have small : D Γ (lower x r) 30100 := by
    apply ((fwd (c.describe (by omega) x) |>.mp lt).left).enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega
  have i : formulaRank (guard (top : Raw (.raw::F))) ≤ 3000 :=
    (guardRank _).le.trans (by decide)
  have j : formulaRank (value P (.here : Idx (.raw::F)) (up x)) ≤ 3000 :=
    (valueRank c.size ..).trans (by decide)
  have u := (c.raw (by omega) small).mp ((Local.packCost (Γ:=Γ) i j).mp yes)
  let L := gateway r b
  have g₀ : Deduction (L::Γ) L 3000 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v := Local.sendCost (Γ:=L::Γ) i j
    ((lowerRank (.here : Idx (.raw::F)) (up r)).le.trans (by decide))
    ((imageRank (up b) .here).trans (by decide))
    g₀
  have out : D (L::Γ) (answer P b x) 40010 := by
    apply (v.mp (u.weaken _)).enlarge <;> decide
  apply ((c.entry (by omega)).cut out).enlarge _ (by decide)
  have n₁ := answerRank c.size b x
  have n₂ := imageRank (up b) .here
  simp only [formulaRank,gateway,formulaRank_all,guardRank,lowerRank,K]
  omega

/-! Transport the existential statements before exposing their witnesses. -/
open GraphKit (depth_ex depth_rename depth_and)
open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)
open private Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

def ticket (P : HF.Formula 2) : HF.Formula 2 :=
  ex (andF (ex (entry 3 1 0)) (rename (two 0 1) P))

private theorem ticketCost (size : depth P ≤ 574) : depth (ticket P) ≤ 580 := by
  have q : depth (entry 3 1 0 : HF.Formula 4) = 24 := rfl
  rw [ticket,depth_ex,depth_and,depth_ex,q,depth_rename]
  omega

theorem readAsk (P : HF.Formula 2) (x : Idx F) :
    ambient (ex P) (nm ∘ (fun _ : Fin 1 => x)) = ask P x := by
  rw [Stored.readExists]
  exact congrArg quantified (congrArg (ambient P) (funext
    (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem readDomain (σ : Fin n → Idx F) (i j : Fin n) :
    ambient (ex (entry i.succ j.succ 0)) (nm ∘ σ) = imageOf (σ i) (σ j) := by
  rw [Stored.readExists,readEntry]
  rfl

theorem readBoth (P Q : HF.Formula n) (σ : Fin n → Idx F) :
    ambient (andF P Q) (nm ∘ σ) = both (ambient P (nm ∘ σ)) (ambient Q (nm ∘ σ)) := rfl

theorem readTicket (P : HF.Formula 2) (x b : Idx F) :
    ambient (ticket P) (nm ∘ two x b) = answer P b x := by
  rw [ticket,Stored.readExists,readBoth,Local.ambientRename]
  rw [show (3 : Fin 4) = Fin.succ 2 from rfl, show (1 : Fin 4) = Fin.succ 0 from rfl,readDomain]
  apply congrArg quantified
  refine congrArg₂ both rfl (congrArg (ambient P) ?_)
  exact funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

theorem Context.switch (c : Context Γ P g a b r d) (ed : d ≤ 40)
    (hx : H Γ x 30100) (hu : H Γ u 30100) (same : D Γ (ep x u) 30100)
    (lt : D Γ (lit u a) 30000) (yes : D Γ (ask P x) 1000) :
    D Γ (answer P b x) 50400 := by
  have fwd := (changeNames (d:=30100) c.graph.m.l (by omega)
    (ex P) (by rw [depth_ex]; have := c.size; omega) (fun _ : Fin 1 => x) (fun _ => u)
    (fun _ => hx) (fun _ => hu) (fun _ => same)).1
  rw [readAsk,readAsk] at fwd
  have witness := c.atLiteral ed lt ((fwd.mp yes).enlarge (by simp) (by decide))
  have hb : H Γ b 30100 := Stored.grow c.live (by omega)
  have refl := reflexive c.graph.m.l (by omega) hb
  have rev := (changeNames (d:=30200) c.graph.m.l (by omega) (ticket P) (ticketCost c.size)
    (two x b) (two u b)
    (Fin.cases (Stored.grow hx) (Fin.cases (Stored.grow hb) fun i => i.elim0))
    (Fin.cases (Stored.grow hu) (Fin.cases (Stored.grow hb) fun i => i.elim0))
    (Fin.cases (Stored.grow same) (Fin.cases (Stored.grow refl) fun i => i.elim0))).2
  rw [readTicket,readTicket] at rev
  exact (rev.mp witness).enlarge (by simp) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
end
