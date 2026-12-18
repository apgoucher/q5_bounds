import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderVary
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderReject

/-! # Reading the parent of a generalisation

The child formula before generalisation and the body after generalisation
can have different codes. At an extended stack, the syntax calculation
supplies a live assignment for the old code and an implication to the new
reading. Only that calculation depends on the substitution algorithm.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry fit room)
open MP (sat satMap satDepth)
open MP.Witness (fork into parts)
open Prepared (shiftSlots)
open Recognize (site)
open Row.Rejection (decoderGround rootNum liveAssignment)
open HistoryAgreement.Graph (Ground formulaViewDepth)
open private Line.rename_and Line.rename_ex Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D V a b y x z : Fin n}

def every (U D V b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 V.succ) (sat U.succ D.succ b.succ 0))

def reassign (U D V b y z : Fin n) :=
  ex (andF (.mem 0 V.succ) ((sat U.succ D.succ b.succ 0).imp
    (sat U.succ D.succ y.succ z.succ)))

theorem everyMap (f : Fin n → Fin m) (U D V b : Fin n) :
    rename f (every U D V b) = every (f U) (f D) (f V) (f b) := by
  rw [every,rename,rename,rename,satMap]
  rfl

theorem useAssignment (p : Pf Γ (every U D V b) 0)
    (q : Pf Γ (reassign U D V b y z) (2^241)) :
    Pf Γ (sat U D y z) (2^241 + 48) := by
  let R := andF (HF.Formula.mem 0 V.succ) ((sat U.succ D.succ b.succ 0).imp
    (sat U.succ D.succ y.succ z.succ))
  have sr : depth R ≤ 500 := by
    simp only [R,depth_and,depth,satDepth]
    decide
  have w : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have h := Strong.raise R p
  rw [everyMap] at h
  have se : price (every U.succ D.succ V.succ b.succ) ≤ Strong.K := by
    apply fit
    simp only [every,depth,satDepth]
    decide
  have g := (h.allE 0).enlarge (max_le le_rfl se) le_rfl
  rw [rename,rename,satMap] at g
  have c := fit (sr.trans (by decide))
  change Pf Γ (sat U D y z) (max (2^241) 100 + 48)
  refine q.exE (p:=R) (q:=sat U D y z) ?_ (room (by rw [depth_ex]; omega))
    (room (by rw [satDepth]; decide))
  rw [satMap]
  exact pad (ap (w.right c) (ap g (w.left c))) (by decide)

/-- The universal binder is interpreted by the satisfaction equation
in the current row. No external satisfaction oracle occurs here. -/
theorem parent (A : MP.Witness.Reach.Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (live : Pf Γ (.mem x U) 8192)
    {t : Fin n} (nt : Pf Γ (number t) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t 9) (2^242+2^232)) (pair : Pf Γ (pairF t y a) 48)
    (w : Pf Γ (Rejection.onStacks U D y x) (2^241 + 9048)) :
    Pf Γ (sat U D a x) (2^242 + 2^241 + 2^233) := by
  let T := numeralF t 9
  let P := pairF t y a
  let i := Force.comp (Force.addContext Γ T) (Force.addContext (T :: Γ) P)
  have h := Rejection.tagNine (t:=t) (y:=y) (a:=a) (A.map i) D
    (extra P (extra T nt)) (extra P (extra T ny))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have e := Rejection.introduceAll h.1 h.2 (extra P (extra T w))
  have s := Rejection.universalView live ((e.inlineProof (extra T pair)).inlineProof tag)
  have g := G.formulaEquation na D x
  have r := formulaViewDepth U D a x
  have c : price (DecoderLookup.iffF (sat U D a x)
      (HistoryAgreement.Graph.formulaView U D a x)) ≤ Strong.K :=
    fit (by rw [DecoderLookup.iffDepth,satDepth]; omega)
  exact pad (ap (g.right c) s) (by decide)

/-- The assignment test at an actual stack extension. Both formula codes
are explicit. In particular the test does not identify them. -/
def Aligned (Γ : List (HF.Formula n)) (U D V b y x : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
    Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 → Pf Δ (.mem τ (f U)) 8192 →
    Pf Δ (reassign (f U) (f D) (f V) (f b) (f y) τ) (2^241)

theorem fromAligned (G : Ground Γ U) (live : Pf Γ (.mem x U) 8192)
    (allOld : Pf Γ (every U D V b) 0) (s : Aligned Γ U D V b y x) :
    Pf Γ (Rejection.onStacks U D y x) (2^241 + 9048) := by
  refine Rejection.vary (d:=2^241+48) G live ?_
  intro m Δ f e h τ uh ord here
  have old := carry e allOld
  rw [everyMap] at old
  exact useAssignment old (s e h τ uh ord here)

namespace Generalization

abbrev loc : Fin 17 → Fin 21 := shifted id
abbrev hypotheses := atAll loc 0 :: opened (initial 2) 4
abbrev parsed := fork hypotheses (loc 10)
abbrev packet : Fin 17 → Fin 23 := shiftSlots 21 2 ∘ loc

/-- The remaining substitution calculation relates the syntactic premise
in slot 2 to the decoded body of the quantified formula in slot 0. -/
def Checked : Prop :=
  Aligned parsed (packet (site 2)) (packet (site 3)) (packet 8) 2 0 (packet 9)

private theorem toRow : Force.extend loc Rejection.seeded hypotheses := by
  have u : Force.extend id Rejection.seeded (initial 2) := by
    intro p hp
    rw [renameId]
    rcases List.mem_cons.mp hp with rfl|i
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (Rejection.keepTable _ i))
  have e := Force.comp (Force.comp u (into (initial 2) 4))
    (into (fork (initial 2) 4) 1)
  have g := Force.comp e (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  exact g

/-- Read the head of the formula at tag 29 using the same rejection
scanner as for the implication branch. -/
theorem decodedTag (scan : Rejection.Probe.Shared) :
    Pf parsed (numeralF 1 9) (2^242+2^232) := by
  have first := into (initial 2) 4
  have second := into (fork (initial 2) 4) 1
  have ex := Force.addContext (opened (initial 2) 4) (atAll loc 0)
  have h := Force.comp ex (into hypotheses (loc 10))
  have e : Force.extend packet Rejection.seeded parsed := Force.comp toRow (into hypotheses (loc 10))
  have t := carry (Force.comp first (Force.comp second h)) Rejection.tagAt29
  rw [Line.rename_num] at t
  exact Rejection.Probe.Binder.tagOfChild scan e
    (Rejection.Probe.Parts.atFork hypotheses (loc 10))
    ((Rejection.Probe.Parts.atFork (initial 2) 4).map (Force.comp second h))
    ((Rejection.Probe.Parts.atFork (fork (initial 2) 4) 1).map h) t

private theorem antecedent :
    Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
  have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
  rw [atAll,Children.answer,MP.satAt] at h
  exact h

open Rejection.Probe (Tester)

/-- Install the comparison law outside the variation over new stack heads.
The proof of the scanner is paid once, even for a comparison that uses the
head to choose its target index. -/
def UnderTest : Prop :=
  ∀ Δ, Force.extend id parsed Δ →
    Tester MatrixEval.RejectPath.Unary.bad Δ packet →
    Aligned Δ (packet (site 2)) (packet (site 3)) (packet 8) 2 0 (packet 9)

private theorem liftHere {Δ : List (HF.Formula 23)} {p : HF.Formula 23} {d : Nat}
    (e : Force.extend id parsed Δ) (h : Pf parsed p d) : Pf Δ p d := by
  have l := carry e h
  rw [renameId] at l
  exact l

theorem UnderTest.read (s : UnderTest) (scan : Rejection.Probe.Shared) :
    FromAll (opened (initial 2) 4) (shifted id) 0 := by
  have j := into hypotheses (loc 10)
  have i : Force.extend packet Rejection.seeded parsed := Force.comp toRow j
  have live := carry i liveAssignment
  have g := decoderGround.map i
  have old := carry j antecedent
  rw [everyMap] at old
  obtain ⟨nt,ny,p⟩ := parts hypotheses (loc 10)
  have r := Rejection.lookupSplitAt toRow (MP.numMap toRow rootNum)
  let a := loc 10
  let u := DecoderArithmetic.components (1 : Fin 23) 0 (shiftSlots 21 2 a)
  have split : Pf hypotheses (Prepared.telescope 21 2 u) (2^226) := r
  have c : Pf parsed (rename (shiftSlots 21 2) (conclusion loc)) (2^242 + 2^241 + 2^233 + 3) := by
    rw [conclusion,renameAnswer,Children.answer,MP.satAt]
    refine Rejection.Probe.TestLaw.withUnary (d:=2^242 + 2^241 + 2^233)
      (q:=sat (packet (site 2)) (packet (site 3)) (packet 10) (packet 9))
      i (by rw [satDepth]; decide) ?_
    intro Δ e test
    have w := fromAligned (g.map e) (liftHere e live) (liftHere e old) (s Δ e test)
    exact parent (Rejection.lookupBase.map (Force.comp i e)) (g.map e)
      (liftHere e (MP.numMap i rootNum)) (liftHere e live)
      (pad (liftHere e nt) (by decide)) (pad (liftHere e ny) (by decide))
      (liftHere e (decodedTag scan)) (liftHere e p) w
  have sz : price (Prepared.telescope 21 2 u) + 64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit a) + 64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock split c sz
    (room ((Children.answerDepth ..).trans (by decide)))) (by decide)

theorem Checked.read (s : Checked) (scan : Rejection.Probe.Shared) :
    FromAll (opened (initial 2) 4) (shifted id) 0 := by
  refine UnderTest.read ?_ scan
  intro Δ e _ m Φ f i
  exact s (Force.comp e i)

end Generalization

structure Transfers : Prop where
  generalize : Generalization.UnderTest
  weaken : FromAll (opened (initial 1) 4) (shifted id) 0
  substitute : FromAll (opened substitution 0) (shifted subMap) 0

theorem Transfers.tests (a : Transfers) (scan : Rejection.Probe.Shared) : Test 2 ∧ Test 1 ∧ Test 0 := by
  have live (tag : Fin 17) : Pf (initial tag) (.mem 9 8) 96 :=
    inheritRow tag (Recognize.anchor Ξ).assigned
  have sub : Pf substitution (.mem (subMap 9) (subMap 8)) 96 :=
    carry (into (initial 0) 4) (live 0)
  apply Assignments.tests _ MP.Witness.Reach.pull
  exact ⟨(Generalization.UnderTest.read a.generalize scan).select (openLive (ρ:=id) (live 2) 4),
    a.weaken.select (openLive (ρ:=id) (live 1) 4),
    a.substitute.select (openLive (ρ:=subMap) sub 0)⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
