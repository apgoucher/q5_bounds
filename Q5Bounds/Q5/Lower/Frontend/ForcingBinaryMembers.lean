import Q5Bounds.Q5.Lower.Frontend.CodeOwnerBinary
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflect
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain
import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollectionFormula

/-! # Reflecting a witness for two members of a regular set -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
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
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}
open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
open private Stored.grow Stored.rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open Stored
open private Stored.sectionRule from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
open SetArithmetic (two three)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 3} {r : Idx F}
open GraphKit (Clause failureTest standard)
open Uniform (inputScope)
open Reflect (right lowerRank)
variable {s : Idx F}
open private Stored.putMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain

/-! ## Opening both marked parameters of the regularity test -/

def value (P : HF.Formula 3) (z x y : Idx F) := ambient P (three (nm z) (nm x) (nm y))
def condition (P : HF.Formula 3) (x y : Idx F) : Form (.raw :: F) :=
  Local.evidence (guard top) (value P .here (up x) (up y))
def input (P : HF.Formula 3) (r x y : Idx F) : Form F :=
  ((condition P x y).existsFreeTop Kind.raw).imp
    (((lower .here (up r)).conj (condition P x y)).existsFreeTop Kind.raw)
def inner (P : HF.Formula 3) (r y : Idx F) : Form F :=
  ((lower .here (up r)).imp ((lower (up y) (up r)).imp
    (input P (up r) .here (up y)))).forallFreeTop Kind.raw
def every (P : HF.Formula 3) (r : Idx F) : Form F :=
  (inner P (up r) .here).forallFreeTop Kind.raw

theorem valueRank (h : depth P ≤ 150) (z x y : Idx F) : formulaRank (value P z x y) ≤ 640 :=
  (ambientCost P _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _).trans (by decide))

theorem rValue (φ : VariableRenaming F G) (P : HF.Formula 3) (z x y : Idx F) :
    (value P z x y).renameFree φ = value P (φ z) (φ x) (φ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming φ (value P z x y)).symm ?_
  change inst (ambient P (three (nm z) (nm x) (nm y))) (VariableSubstitution.of_renaming φ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rCond (φ : VariableRenaming F G) (P : HF.Formula 3) (x y : Idx F) :
    (condition P x y).renameFree (VariableRenaming.lift φ) = condition P (φ x) (φ y) := by
  simp only [condition,Local.evidence,rConj]
  exact congrArg₂ Formula.conj rfl (congrArg Formula.neg
    (congrArg₂ Formula.imp (rValue (VariableRenaming.lift φ) P .here (up x) (up y)) rfl))

theorem rAt (φ : VariableRenaming F G) (P : HF.Formula 3) (r x y : Idx F) :
    (input P r x y).renameFree φ = input P (φ r) (φ x) (φ y) := by
  simp only [input,rImp,Q5Bounds.Frontend.Sets.rename_exists,rConj]
  rw [rCond φ P x y]; rfl

theorem rInner (φ : VariableRenaming F G) (P : HF.Formula 3) (r y : Idx F) :
    (inner P r y).renameFree φ = inner P (φ r) (φ y) := by
  rw [inner,rename_forall,rImp,rImp,rAt]; rfl

theorem rEvery (φ : VariableRenaming F G) (P : HF.Formula 3) (r : Idx F) :
    (every P r).renameFree φ = every P (φ r) := by
  rw [every,rename_forall,rInner]; rfl

theorem irank (h : depth P ≤ 150) (r x y : Idx F) : formulaRank (input P r x y) ≤ 700 := by
  have v := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  simp only [input,condition,Local.evidence,formulaRank,formulaRank_ex,sortRank,guardRank,lowerRank]
  omega

theorem innerRank (h : depth P ≤ 150) (r y : Idx F) : formulaRank (inner P r y) ≤ 720 := by
  have q := irank h (up r) .here (up y)
  simp only [inner,formulaRank_all,formulaRank,lowerRank]
  omega

theorem fromTest (h : depth P ≤ 150) (c : failureTest (.imp P .bot) ∈ standard requests) :
    D context (every P right) 124 := by
  have v : Deduction (liftHyps .raw (liftHyps .raw context))
      ((lower .here (up (up right))).imp
       ((lower (up .here) (up (up right))).imp (input P (up (up right)) .here (up .here)))) 5961 112 :=
    Local.Owner.Binary.reflectAtOwner P c
  apply v.allI.allI.enlarge _ (by decide)
  have q := irank h (up (up right)) .here (up .here)
  simp only [formulaRank_all,formulaRank,lowerRank,K]
  omega

/-! ## Binary reflection in a growing context -/

structure Context (Γ : Assumptions F) (P : HF.Formula 3) (a r : Idx F) (d : Nat) : Prop where
  laws : RawSeparate.Laws Γ (14142+d)
  size : depth P ≤ 150
  region : D Γ (Stored.sectionRule a r) (d+8)
  test : D Γ (every P r) (d+130)
  live : H Γ a (d+8)

theorem Context.weaken (c : Context Γ P a r d) (q : Form F) :
    Context (q::Γ) P a r (d+1) :=
  ⟨by rw [← Nat.add_assoc]; exact c.laws.weaken q,
    c.size,c.region.weaken q,c.test.weaken q,c.live.weaken q⟩

theorem Context.lift (c : Context Γ P a r d) :
    Context (liftHyps .raw Γ) P (up a) (up r) (d+1) := by
  have h := c.region.lift .raw
  have p := c.test.lift .raw
  rw [Stored.sectionRule,weaken_forall] at h
  rw [Compose.weaken,rEvery] at p
  exact ⟨by rw [← Nat.add_assoc]; exact c.laws.lift .raw,c.size,h,p,c.live.lift .raw⟩

theorem fromDomain (h : depth P ≤ 150) (c : failureTest (.imp P .bot) ∈ standard requests) :
    Context Local.GraphDomain.scope P .here (up right) 0 := by
  have p := (fromTest h c).lift .raw
  rw [Compose.weaken,rEvery] at p
  have v : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  exact ⟨setupInputs.laws,h,v.left.enlarge (by decide +kernel) (by decide),
    Stored.grow (p.weaken _),v.right.left.enlarge (of_decide_eq_true rfl) (by decide)⟩

theorem Context.describe (c : Context Γ P a r d) (ed : d ≤ 50) (x : Idx F) :
    D Γ ((lit x a).iff ((lower x r).conj (guard (nm x)))) 100 := by
  have h := c.region
  unfold Stored.sectionRule at h
  have v := h.allE (nm x)
  rw [atRaw,rIff,rConj] at v
  apply v.enlarge (of_decide_eq_true rfl)
  omega

theorem Context.raw (c : Context Γ P a r d) (ed : d ≤ 50)
    (s₁ : D Γ (lower x r) 30100) (s₂ : D Γ (lower y r) 30100) : D Γ (input P r x y) 30110 := by
  have h := c.test
  unfold every at h
  have v := h.allE (nm y)
  rw [atRaw,rInner] at v
  have k := innerRank c.size (up r) .here
  have h' : D Γ (inner P r y) 200 := by
    apply v.enlarge _ (by omega)
    unfold K; omega
  unfold inner at h'
  have u := h'.allE (nm x)
  rw [atRaw,rImp,rImp,rAt] at u
  apply ((u.mp s₁).mp s₂).enlarge _ (by decide)
  have k := irank c.size (up r) .here (up y)
  have l := irank c.size r x y
  simp only [formulaRank,lowerRank,K]; omega

/-! ## Reflect a witness for a pair of literal members -/

/-! The witness returned below the cutoff belongs to the domain literally. -/

def ask (P : HF.Formula 3) (x y : Idx F) : Form F :=
  quantified (value P .here (up x) (up y))
def answer (P : HF.Formula 3) (b x y : Idx F) : Form F :=
  quantified (both (mem .here (up b)) (value P .here (up x) (up y)))
def gateway (r b : Idx F) : Form F :=
  ((lower .here (up r)).imp ((guard top).imp
    (mem .here (up b)))).forallFreeTop Kind.raw

theorem answerRank (h : depth P ≤ 150) (b x y : Idx F) :
    formulaRank (answer P b x y) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  have m := memRank .here (up b)
  simp only [answer,quantified,both,formulaRank,formulaRank_all,guardRank]
  omega

theorem askRank (h : depth P ≤ 150) (x y : Idx F) :
    formulaRank (ask P x y) ≤ 2500 := by
  have a := valueRank h (.here : Idx (.raw :: F)) (up x) (up y)
  simp only [ask,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem Context.entry (c : Context Γ P a r d) (ed : d ≤ 40) : D Γ (gateway r a) 50210 := by
  let q := lower (.here : Idx (.raw :: F)) (up r)
  let Δ := guard top :: q :: liftHyps .raw Γ
  have h := (c.lift.weaken q).weaken (guard top)
  have m : Deduction Δ q 0 0 := .hyp (.there .here)
  have t : Deduction Δ (guard top) 0 0 := .hyp .here
  have u : D Δ (lit .here (up a)) 200 := by
    apply ((h.describe (by omega) .here).backward.mp (m.andI t)).enlarge _ (by decide)
    simp only [q,formulaRank,guardRank,litRank,lowerRank,K]; omega
  have y : H Δ .here 100 := t.enlarge (by decide) (by decide)
  have e := reflexive (d:=29000) h.laws (by omega) (Stored.grow y)
  have out := Stored.putMember (d:=30100) (Stored.grow u) (Stored.grow e)
  apply out.intro.intro.allI.enlarge _ (by decide)
  have i := memRank .here (up a)
  simp only [formulaRank,q,guardRank,lowerRank,K]
  omega

theorem Context.parts (c : Context Γ P a r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) : D Γ (lower x r) 30100 ∧ H Γ x 30100 := by
  have p := (fwd (c.describe (by omega) x)).mp lt
  constructor
  · apply p.left.enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega
  · apply p.right.enlarge _ (by decide)
    simp only [formulaRank,lowerRank,guardRank,litRank,K]; omega

theorem Context.atLiteral (c : Context Γ P a r d) (ed : d ≤ 40)
    (lt : D Γ (lit x a) 30000) (lt' : D Γ (lit y a) 30000)
    (yes : D Γ (ask P x y) 40000) :
    D Γ (answer P a x y) 50300 := by
  have i : formulaRank (guard (top : Raw (.raw::F))) ≤ 3000 :=
    (guardRank _).le.trans (by decide)
  have j : formulaRank (value P (.here : Idx (.raw::F)) (up x) (up y)) ≤ 3000 :=
    (valueRank c.size ..).trans (by decide)
  have u := (c.raw (by omega) (c.parts ed lt).1 (c.parts ed lt').1).mp ((Local.packCost (Γ:=Γ) i j).mp yes)
  let L := gateway r a
  have g₀ : Deduction (L::Γ) L 3000 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v := Local.sendCost (Γ:=L::Γ) i j
    ((lowerRank (.here : Idx (.raw::F)) (up r)).le.trans (by decide))
    ((memRank .here (up a)).trans (by decide))
    g₀
  have out : D (L::Γ) (answer P a x y) 40010 := by
    apply (v.mp (u.weaken _)).enlarge <;> decide
  apply ((c.entry (by omega)).cut out).enlarge _ (by decide)
  have n₁ := answerRank c.size a x y
  have n₂ := memRank .here (up a)
  simp only [formulaRank,gateway,formulaRank_all,guardRank,lowerRank,K]
  omega

/-! ## Change both representatives while the witness remains bound -/

section
open GraphKit (depth_ex depth_rename depth_and)
open VonNeumannArithmetic (andF ex)
open SetArithmetic (rename)
open private Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

def ticket (P : HF.Formula 3) : HF.Formula 3 :=
  ex (andF (.mem 0 3) (rename (three 0 1 2) P))

private theorem ticketCost (size : depth P ≤ 150) : depth (ticket P) ≤ 580 := by
  have q : depth (.mem 0 3 : HF.Formula 4) = 0 := rfl
  rw [ticket,depth_ex,depth_and,q,depth_rename]
  omega

theorem readAsk (P : HF.Formula 3) (x y : Idx F) :
    ambient (ex P) (nm ∘ two x y) = ask P x y := by
  rw [Stored.readExists]
  exact congrArg quantified (congrArg (ambient P) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))))

theorem readTicket (P : HF.Formula 3) (x y a : Idx F) :
    ambient (ticket P) (nm ∘ three x y a) = answer P a x y := by
  rw [ticket,Stored.readExists,Reflect.readBoth,Local.ambientRename]
  apply congrArg quantified
  refine congrArg₂ both rfl (congrArg (ambient P) ?_)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

theorem Context.switch (c : Context Γ P a r d) (ed : d ≤ 40)
    (hx : H Γ x 30100) (hy : H Γ y 30100)
    (sx : D Γ (ep x u) 30100) (sy : D Γ (ep y v) 30100)
    (lt : D Γ (lit u a) 30000) (lt' : D Γ (lit v a) 30000)
    (yes : D Γ (ask P x y) 1000) : D Γ (answer P a x y) 50400 := by
  have hu := (c.parts ed lt).2
  have hv := (c.parts ed lt').2
  have forward := (changeNames (d:=30100) c.laws (by omega)
    (ex P) (by rw [depth_ex]; have := c.size; omega) (two x y) (two u v)
    (Fin.cases hx (Fin.cases hy fun i => i.elim0))
    (Fin.cases hu (Fin.cases hv fun i => i.elim0))
    (Fin.cases sx (Fin.cases sy fun i => i.elim0))).1
  rw [readAsk,readAsk] at forward
  have witness := c.atLiteral ed lt lt' ((forward.mp yes).enlarge (by simp) (by decide))
  have ha : H Γ a 30100 := Stored.grow c.live (by omega)
  have refl := reflexive c.laws (by omega) ha
  have rev := (changeNames (d:=30200) c.laws (by omega) (ticket P) (ticketCost c.size)
    (three x y a) (three u v a)
    (Fin.cases (Stored.grow hx) (Fin.cases (Stored.grow hy) (Fin.cases (Stored.grow ha) fun i => i.elim0)))
    (Fin.cases (Stored.grow hu) (Fin.cases (Stored.grow hv) (Fin.cases (Stored.grow ha) fun i => i.elim0)))
    (Fin.cases (Stored.grow sx) (Fin.cases (Stored.grow sy) (Fin.cases (Stored.grow refl) fun i => i.elim0)))).2
  rw [readTicket,readTicket] at rev
  exact (rev.mp witness).enlarge (by simp) (by decide)
end

/-! ## Eliminate both quotient memberships under the original guards -/

theorem rAsk (φ : VariableRenaming F G) (P : HF.Formula 3) (x y : Idx F) :
    (ask P x y).renameFree φ = ask P (φ x) (φ y) := by
  rw [ask,quantified,rImp,rename_forall,rImp,rImp,rValue]; rfl

theorem rAnswer (φ : VariableRenaming F G) (P : HF.Formula 3) (a x y : Idx F) :
    (answer P a x y).renameFree φ = answer P (φ a) (φ x) (φ y) := by
  rw [answer,quantified,rImp,rename_forall,rImp,rImp,both,rImp,rImp,rImp,RawCollect.rMem,rValue]
  rfl

private theorem representative {Q : Form F} (q : formulaRank Q ≤ 2500)
    (i : D Γ (mem x a) 100)
    (body : let Δ := Quot.pick x a :: liftHyps .raw Γ
            D Δ (lit .here (up a)) 1 → D Δ (ep (up x) .here) 1 →
              D Δ (Q.weakenFree Kind.raw) e) : D Γ Q (max 100 e + 8) := by
  rw [memOpen] at i
  have w : D (Quot.pick x a :: liftHyps .raw Γ)
      ((lit .here (up a)).conj (ep (up x) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨j,k⟩ := splitBoth w ((pickRank x a).trans (by decide))
  apply (i.exE (b:=Quot.pick x a) (q:=Q) (body j k)).enlarge
  · have e' : formulaRank (Quot.pick x a) ≤ 18 := pickRank x a
    unfold K; omega
  · omega

theorem Context.ofMembers (c : Context Γ P a r d) (ed : d ≤ 30)
    (hx : H Γ x 10) (hy : H Γ y 10)
    (mx : D Γ (mem x a) 10) (my : D Γ (mem y a) 10)
    (yes : D Γ (ask P x y) 10) : D Γ (answer P a x y) 50416 := by
  refine representative (e:=50408) (x:=x) (a:=a) (answerRank c.size ..) (Stored.grow mx) ?_
  intro _ lx sx
  let q := Quot.pick x a
  let s := Quot.pick (up y) (up a)
  have m := (my.lift .raw).weaken q
  rw [Compose.weaken,RawCollect.rMem] at m
  rw [Compose.weaken,rAnswer]
  refine representative (e:=50400) (x:=up y) (a:=up a) (answerRank c.size ..) (Stored.grow m) ?_
  intro _ ly sy
  have i := (((yes.lift .raw).weaken q).lift .raw).weaken s
  simp only [Compose.weaken,rAsk] at i
  have j := (sx.lift .raw).weaken s
  rw [Compose.weaken,Compose.rEp] at j
  rw [Compose.weaken,rAnswer]
  exact ((c.lift.weaken q).lift.weaken s).switch (x:=up (up x)) (y:=up (up y))
    (u:=up .here) (v:=.here) (by omega)
    (Stored.grow ((((hx.lift .raw).weaken q).lift .raw).weaken s))
    (Stored.grow ((((hy.lift .raw).weaken q).lift .raw).weaken s))
    (Stored.grow j) (Stored.grow sy)
    (Stored.grow ((lx.lift .raw).weaken s)) (Stored.grow ly) (Stored.grow i)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Binary
end
