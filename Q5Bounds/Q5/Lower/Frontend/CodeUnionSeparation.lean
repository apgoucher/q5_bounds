import Q5Bounds.Q5.Lower.Frontend.CodeUnionRestrict
import Q5Bounds.Q5.Lower.Frontend.CodeEquationSeparation

/-! # Separation for the filter in the equality-graph construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
variable {P : HF.Formula 5}

theorem bothAt (room : 4096 ≤ k) {p q : Form F} (rp : formulaRank p ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction Γ p k d) (i : Deduction Γ q k d) :
    Deduction Γ (both p q) k (d+4) := by
  have r : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (h.weaken _)).mp (i.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem bothI {p q : Form F} (rp : formulaRank p ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction Γ p K d) (i : Deduction Γ q K d) :
    Deduction Γ (both p q) K (d+4) :=
  bothAt (by decide) rp rq h i

theorem targetRank (p : depth P ≤ 100) : formulaRank (target P) ≤ 430 := by
  have a := argRank P params zed p
  have b := memRank zed A
  simp only [target,predAt,both,formulaRank]; omega

theorem put {Ξ : Assumptions T} (b : Idx J)
    (h : Deduction Ξ (lit .here (up b)) sepK 16277)
    (e : Deduction Ξ (ep (up zed) .here) 100 1) :
    Deduction Ξ ((mem zed b).weakenFree Kind.raw) sepK 16280 := by
  rw [memOpen]
  have m : Deduction Ξ (Quot.pick zed b) sepK 16279 := by
    apply (h.andI e).enlarge _ (by decide)
    have a : formulaRank (lit .here (up b)) = 0 := rfl
    have c := epRank (up zed) .here
    simp only [sepK,formulaRank,a]; omega
  obtain ⟨u,ur,uh⟩ := m
  refine ⟨u.exIHere,?_,?_⟩
  · erw [rank_exIHere]
    have a := pickRank zed b
    simp only [sortRank,sepK] at ur ⊢
    omega
  · erw [height_exIHere]; omega

theorem openMember {q r : Form J} {b : Idx J} (rq : formulaRank q ≤ 512) (rp : formulaRank r ≤ 512)
    (m : Deduction (q :: candidate P) (mem zed b) sepK 8)
    (h : Deduction (branch P q b) (r.weakenFree Kind.raw) sepK 16284) :
    Deduction (candidate P) (q.imp r) sepK 16289 := by
  rw [memOpen] at m
  apply (m.exE (q:=r) (b:=Quot.pick zed b) h).intro.enlarge _ (by decide)
  have a := pickRank zed b
  simp only [sepK,formulaRank]; omega

theorem outgoing (p : depth P ≤ 100) :
    Deduction (candidate P) ((mem zed H).imp (target P)) sepK 16289 := by
  refine openMember (b:=H) ((memRank ..).trans (by decide)) ((targetRank p).trans (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide)) ?_
  let q := mem zed H
  obtain ⟨m,e⟩ := picked P q H
  obtain ⟨l,hit⟩ := dissect p (pointOut p (branchPoint p) m)
  have f := (transfer p q H l).2
  have z := (f.mp hit).enlarge (show _ ≤ sepK from by decide) (show _ ≤ 16280 from by decide)
  have u := put A (l.enlarge (by decide) (by decide)) e
  change Deduction (branch P q H)
    (both ((mem zed A).weakenFree Kind.raw) ((atArg P params zed).weakenFree Kind.raw)) sepK 16284
  rw [argShift]
  refine bothAt (k:=sepK) (by decide) ?_ ((argRank _ _ _ p).trans (by decide)) u z
  rw [formulaRank_weaken]
  exact (memRank ..).trans (by decide)

theorem incoming (p : depth P ≤ 100) :
    Deduction (candidate P) ((target P).imp (mem zed H)) sepK 16289 := by
  have h : Deduction (target P :: candidate P) (target P) sepK 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨m,r⟩ := ForcedFinish.Link.Convert.get (p:=mem zed A) (q:=atArg P params zed)
    (show formulaRank (target P)+16 ≤ sepK from
      (Nat.add_le_add_right (targetRank p) 16).trans (by decide)) h
  refine openMember ((targetRank p).trans (by decide)) ((memRank ..).trans (by decide)) m ?_
  obtain ⟨a,e⟩ := picked P (target P) A
  have y := (transfer p (target P) A (a.enlarge (by decide) (by decide))).1
  have z := (r.lift .raw).weaken (Quot.pick zed A)
  rw [argShift] at z
  have l := pointIn p (branchPoint p) a ((y.mp z).enlarge (by decide) (by decide))
  exact (put H l e).enlarge le_rfl (by decide)

def describe (P : HF.Formula 5) : Form Owners :=
  ((guard top).imp (both ((mem zed H).imp (target P))
    ((target P).imp (mem zed H)))).forallFreeTop Kind.raw

private theorem guardRank {F : Ctx} (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem descRank (p : depth P ≤ 100) : formulaRank (describe P) ≤ 470 := by
  have a := targetRank p
  have b := memRank zed H
  simp only [describe,target,both,formulaRank,formulaRank_all,guardRank] at a ⊢
  omega

theorem specified (p : depth P ≤ 100) : Deduction (scope P) (describe P) sepK 16295 := by
  have a := targetRank p
  have b := memRank zed H
  have m := bothAt (k:=sepK) (by decide) (p:=(mem zed H).imp (target P)) (q:=(target P).imp (mem zed H))
    (by rw [formulaRank]; omega) (by rw [formulaRank]; omega) (outgoing p) (incoming p)
  apply m.intro.allI.enlarge _ le_rfl
  simp only [target,both,formulaRank,sepK,guardRank] at a ⊢
  omega

theorem freshAt (room : 4096 ≤ k) {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ 512) (a : Deduction Ξ (guard top) k d)
    (b : Deduction Ξ p k d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) k (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (p.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have t : Deduction (no :: Ξ) test k 1 := by
    let q : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) q,?_,?_⟩
    · have z : q.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,guardRank]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,guardRank]; omega
  · omega

theorem fresh {p : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (r : formulaRank p ≤ 512) (a : Deduction Ξ (guard top) K d)
    (b : Deduction Ξ p K d) :
    Deduction Ξ ((quantified p).weakenFree Kind.raw) K (d+4) :=
  freshAt (by decide) r a b

theorem existsAt (p : depth P ≤ 100) : Deduction base (quantified (describe P)) sepK 16303 := by
  have body := freshAt (k:=sepK) (by decide) ((descRank p).trans (by decide))
    ((guardOwner p).enlarge (by decide) (by decide)) (specified p)
  apply ((restrict p).exE (q:=quantified (describe P)) body).enlarge _ (by decide)
  have u := descRank p
  have v : formulaRank (result P) ≤ 432 := ownerRank p _ _ _
  simp only [quantified,formulaRank_all,formulaRank,guardRank,sepK]; omega

def closeAt {F : Ctx} (p : Form (.raw :: F)) : Form F :=
  ((guard top).imp p).forallFreeTop Kind.raw

def statement (P : HF.Formula 5) : Form Uniform.inputScope :=
  closeAt (closeAt (closeAt (closeAt (closeAt (quantified (describe P))))))

theorem close (p : depth P ≤ 100) : Deduction context (statement P) sepK 16313 := by
  have t := existsAt p
  unfold base Quot.Input.add at t
  apply t.intro.allI.intro.allI.intro.allI.intro.allI.intro.allI.enlarge _ le_rfl
  have u := descRank p
  simp only [quantified,formulaRank_all,formulaRank,guardRank,sepK]; omega

def predicate := Atoms.Equation.eligible ⟨3,4,4⟩ 1 2 (0 : Fin 5)

theorem predSmall : depth predicate ≤ 100 :=
  (Atoms.Equation.eligibleDepth ..).trans (by decide)

def indices : Fin 5 → Fin 7 := Fin.cases 0 (fun i => i.succ.succ.succ)

def sepF (P : HF.Formula 5) : HF.Formula 0 :=
  let a := VonNeumannArithmetic.andF (.mem 0 2) (SetArithmetic.rename indices P)
  Atoms.Equation.closeFive (VonNeumannArithmetic.ex (.all
    (VonNeumannArithmetic.andF ((HF.Formula.mem 0 1).imp a) (a.imp (.mem 0 1)))))

private def extend {n : Nat} (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (fun i => (v i).weakenFree Kind.raw)

private def full : Fin 7 → Raw J :=
  extend (extend (extend (extend (extend (extend (extend Fin.elim0))))))

private theorem atSlot (P : HF.Formula 5) :
    ambient (SetArithmetic.rename indices P) full = predAt P zed := by
  rw [Local.ambientRename,predAt,atArg]
  apply congrArg (ambient P)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun i => i.elim0)))))

private def wrapper (p : Form J) : Form Uniform.inputScope :=
  let t := both (mem zed A) p
  let m := both ((mem zed H).imp t) (t.imp (mem zed H))
  closeAt (closeAt (closeAt (closeAt (closeAt (quantified (closeAt m))))))

theorem sepSmall (p : depth P ≤ 100) :
    Deduction context (ambient (sepF P) Fin.elim0) sepK 16313 := by
  change Deduction context (wrapper (ambient (SetArithmetic.rename indices P) full)) sepK 16313
  rw [atSlot]
  exact close p

theorem sepGround (p : depth P ≤ 100) :
    Deduction context (ambient (sepF P) Fin.elim0) K 16313 :=
  (sepSmall p).enlarge (by decide) le_rfl

theorem shape : sepF predicate = Atoms.Equation.separation := rfl

theorem ground :
    Deduction context (ambient Atoms.Equation.separation Fin.elim0) K 16313 := by
  rw [← shape]
  exact sepGround predSmall

end Q5Bounds.Frontend.SetProof.RawSeparate

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Atoms.Equation (separation)

theorem filterAtSetup : Deduction start (Line.read separation Fin.elim0) (2^256) 16323 :=
  Source.Forcing.Realize.Critical.Local.Vacant.closedAtSetup (p:=separation) RawSeparate.ground

def withFilter (Ω : List (HF.Formula 1)) :=
  closedAtInput separation :: withUnion Ω

theorem Background.withFilter {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (SetProof.withFilter Ω) :=
  h.withUnion.consClosed filterAtSetup le_rfl (by decide)

theorem filterInput (Ω : List (HF.Formula 1)) :
    closedAtInput separation ∈ withFilter Ω := List.mem_cons_self

theorem filterUnion (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ withFilter Ω := .tail _ (unionInput Ω)

end Q5Bounds.Frontend.SetProof
end
