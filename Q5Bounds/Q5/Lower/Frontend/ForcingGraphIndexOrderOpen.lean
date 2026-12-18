import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyPack

/-! Open the order and then its carrier at the two slots expected by
FirstHead. The two tables are chosen before any length or check name. -/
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

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace DC
private theorem carryClosed {p : Form (.raw :: F)} {q : HF.Formula 0}
    (i : D Γ (ambient q Fin.elim0) d) :
    D (p :: liftHyps .raw Γ) (ambient q Fin.elim0) (d+2) := by
  have t := i.lift .raw
  rw [shift,show (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 from funext fun i => i.elim0] at t
  exact t.weaken _

open ForcedFinish.Link (quantified)
open private Stored.downNew from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def recordAt (P : HF.Formula 2) (x : Idx F) : Form (.raw :: F) :=
  (guard top).conj (ambient (setF P) (two top (nm (up x))))

theorem recordPrice {P : HF.Formula 2} (p : depth (setF P) ≤ 430) (x : Idx F) :
    formulaRank (recordAt P x) ≤ 3000 := by
  exact max_le ((guardRank _).le.trans (by decide))
    ((ambientCost _ _).trans (by omega))

private theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 3000)
    (u : D Γ (quantified p) (ceiling+130)) :
    D Γ (((guard top).conj p).existsFreeTop Kind.raw) (ceiling+132) := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]; omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]; omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p)
    (by decide) rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank,K]
  omega

private theorem obtainAt {P : HF.Formula 2} (p : depth (setF P) ≤ 430)
    (u : D scope (atGraph kappa (ex (setF P))) (ceiling+130)) :
    D scope ((recordAt P kappa).existsFreeTop Kind.raw) (ceiling+132) := by
  change D scope (ambient (ex (setF P)) (nm ∘ (fun _ => kappa))) _ at u
  rw [Stored.readExists] at u
  have a := expose ((ambientCost _ _).trans (by omega)) u
  have e : nm ∘ Stored.downNew (fun _ : Fin 1 => kappa) = two top (nm (up kappa)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e] at a
  exact a

abbrev firstTable := recordAt edgeF kappa :: liftHyps .raw scope
abbrev tables := recordAt carrierF (up kappa) :: liftHyps .raw firstTable
abbrev positioned := SetArithmetic.three (nm (.here : Idx (.raw :: .raw :: frame)))
  (nm (up .here)) (nm (up (up kappa)))

theorem smallC : depth (setF carrierF) ≤ 430 :=
  GraphKit.Orders.dep_set _ ((GraphKit.Orders.dep_relation ..).trans (by decide))
theorem smallR : depth (setF edgeF) ≤ 430 :=
  GraphKit.Orders.dep_set _ GraphKit.Orders.dep_edge

private theorem closeChoice {P : Form (.raw :: F)} {Q : HF.Formula 1} {x : Idx F}
    (s : formulaRank P ≤ 3000) (t : depth Q ≤ 600)
    (e : D Γ (P.existsFreeTop Kind.raw) d)
    (a : D (P :: liftHyps .raw Γ) (atGraph (up x) Q) h) :
    D Γ (atGraph x Q) (max d (h+3)+1) := by
  have r := (ambientCost Q (fun _ => nm x)).trans (show _ ≤ 3000 by omega)
  refine (e.exE (q:=atGraph x Q) (e:=h) (r:=K) ?_).enlarge ?_ le_rfl
  · rw [Compose.weaken,renameAtGraph]; exact a
  · unfold K atGraph; omega

private theorem carrierInside (o : OrderProof) (l : LevelProof) :
    D firstTable ((recordAt carrierF (up kappa)).existsFreeTop Kind.raw)
      (ceiling+134) := by
  have m := (obtainAt smallC (carrierAt o l)).lift .raw
  rw [Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,recordAt,
    Compose.rConj,binaryMap] at m
  exact m.weaken _

theorem choose (o : OrderProof) (l : LevelProof)
    (h : D tables (atGraph (up (up kappa)) goodHead) (ceiling+512)) :
    D scope (atGraph kappa goodHead) (ceiling+1024) := by
  have e := obtainAt smallR (edgeAt o l)
  have t : depth goodHead ≤ 600 := goodHeadDepth.trans (by decide)
  have g := closeChoice (x:=up kappa) (recordPrice smallC (up kappa)) t (carrierInside o l) h
  exact Stored.grow (closeChoice (x:=kappa) (recordPrice smallR kappa) t e g)

open Hierarchy.FirstHead (readHead checks locate bad)

private theorem firstLimit (o : OrderProof) :
    D scope (atGraph kappa GraphKit.Orders.limitStage) (ceiling+24) := by
  have p : Pf [GraphKit.Orders.both] GraphKit.Orders.both 0 := get List.mem_cons_self
  have s := stageTight
  rw [dcStage,depth_and,GraphKit.Orders.both] at s
  have w := p.right (capGap (by omega))
  have i : Stored.S scope (fun _ => kappa) [GraphKit.Orders.both] ceiling := by
    refine ⟨fun _ => hK,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    rw [Line.read_ambient]
    exact o
  have j := w.transport le_rfl i
  rw [Line.read_ambient] at j
  exact j

private theorem recordFacts {P : HF.Formula 2} (s : depth (setF P) ≤ 430)
    {x : Idx F} :
    H (recordAt P x :: liftHyps .raw Γ) .here 8 ∧
    D (recordAt P x :: liftHyps .raw Γ) (ambient (setF P) (two top (nm (up x)))) 8 := by
  have h : Deduction (recordAt P x :: liftHyps .raw Γ) (recordAt P x) 0 0 := .hyp .here
  have r := recordPrice s x
  rw [recordAt,formulaRank] at r
  constructor
  · apply h.left.enlarge _ (by decide)
    simp only [formulaRank,K]; omega
  · apply h.right.enlarge _ (by decide)
    simp only [formulaRank,K]; omega

structure Challenges : Prop where
  check : D tables (ambient checks positioned) ceiling
  locateFailure : D tables (ambient locate positioned) ceiling
  noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling

theorem firstHead (o : OrderProof) (l : LevelProof) (t : Challenges) :
    D scope (atGraph kappa goodHead) (ceiling+1024) := by
  apply choose o l
  have q := recordFacts (Γ:=scope) (x:=kappa) smallR
  have p := recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have e : H tables (up .here) 10 := (q.1.lift .raw).weaken _
  have k : H tables (up (up kappa)) (ceiling+4) :=
    ((((hK.lift .raw).weaken (recordAt edgeF kappa)).lift .raw).weaken _)
  have live : ∀ i, D tables (guard (positioned i)) (ceiling+32) :=
    Fin.cases (Stored.grow p.1) (Fin.cases (Stored.grow e)
      (Fin.cases (Stored.grow k) fun i => i.elim0))
  have i : D tables (ambient Hierarchy.FirstHead.law Fin.elim0) (ceiling+32) :=
    Stored.grow (carryClosed (carryClosed (atRanks (Hierarchy.FirstHead.inductionAtSetup.enlarge (by decide) le_rfl))))
  have u := (liftAtGraph ((liftAtGraph (firstLimit o)).weaken (recordAt edgeF kappa))).weaken
    (recordAt carrierF (up kappa))
  have a : D tables (ambient Hierarchy.FirstHead.limit positioned) (ceiling+32) := by
    rw [Hierarchy.FirstHead.limit,Local.ambientRename]
    exact Stored.grow u
  have c : D tables (ambient Hierarchy.FirstHead.carrier positioned) (ceiling+32) := by
    rw [Hierarchy.FirstHead.carrier,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow p.2
  have r : D tables (ambient Hierarchy.FirstHead.relation positioned) (ceiling+32) := by
    have t' := (q.2.lift .raw).weaken (recordAt carrierF (up kappa))
    rw [Compose.weaken,binaryMap] at t'
    rw [Hierarchy.FirstHead.relation,Local.ambientRename,SetArithmetic.two_map]
    exact Stored.grow t'
  exact Stored.grow (readHead live i a c r (Stored.grow t.check)
    (Stored.grow t.locateFailure) (Stored.grow t.noContainer))

structure Needs : Prop where
  existence : Existence
  unique : Unique
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  level : LevelProof
  infinity : D scope (atGraph kappa aboveOmega) ceiling
  orders : OrderProof
  smaller : D scope (mem kappa lambda) ceiling
  fixedBelow : D scope (fixedLaw (arrive E) kappa) ceiling
  challenges : Challenges

theorem ranksOf (r : Needs) : Ranks :=
  ranks ⟨⟨r.orders,firstHead r.orders r.level r.challenges,r.smaller,r.fixedBelow⟩,
    r.existence,r.unique,r.cut,r.level,r.infinity⟩

theorem remainingOf (r : Needs) : Local.GraphDomain.remaining :=
  remaining (ranksOf r)

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end

