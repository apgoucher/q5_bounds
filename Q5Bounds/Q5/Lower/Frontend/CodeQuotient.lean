import Q5Bounds.Q5.Lower.Frontend.CodeRankDown
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeRankGround

/-! # The bisimulation pattern at variable arguments

Using variables permits opening the class and member binders without
substitution through the whole expression at each inference. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (relation)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
abbrev R (F : Ctx) := Variable F Kind.raw
abbrev nm (x : R F) : Raw F := .fvar x
def lit (x y : R F) := ScopeCalculus.member (nm x) (nm y)
def mem (x y : R F) := quotientMember (nm x) (nm y)
def ep (x y : R F) : Form F :=
  (RawBisimulation.equalityPattern relation).substitute (.map
    (VariableSubstitution.cons (nm x) (VariableSubstitution.cons (nm y)
      VariableSubstitution.empty)) VariableSubstitution.empty)

open RawBisimulation (Pattern binary equalityPattern)

private def plug (E : Pattern) (x y : R F) : Form F :=
  E.substitute (.map (VariableSubstitution.cons (nm x)
    (VariableSubstitution.cons (nm y) VariableSubstitution.empty)) VariableSubstitution.empty)

private def memberVia (E : Pattern) : Pattern :=
  .existsE .raw ((Formula.rel (σ:=language) .member
    (.cons (.bvar .here) (.cons (.bvar (.there (.there .here))) .nil))).conj
      (binary E (.bvar (.there .here)) (.bvar .here)))

private theorem memberVia_eq (E : Pattern) (x a : R F) :
    plug (memberVia E) x a = ((lit .here (.there a)).conj
      (plug E (.there x) .here)).existsFreeTop Kind.raw := by
  simp only [plug,memberVia,lit,nm,member,binary,Formula.existsFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Formula.substituteMapped,
    Formula.substituteMapped_comp]
  refine congrArg (Formula.existsE (σ:=language) Kind.raw) (congrArg₂ Formula.conj rfl ?_)
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there i => cases i
  · funext s i
    cases i

theorem memOpen (x a : R F) : mem x a =
    ((lit .here (.there a)).conj (ep (.there x) .here)).existsFreeTop Kind.raw :=
  memberVia_eq (equalityPattern relation) x a

end Q5Bounds.Frontend.CodeInduction.Quot
end

/-! # Transport on the member side of quotient membership -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (relation)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
open ForcedFinish.Link.Accept.Natural (memPrice)

def pick (x a : R F) : Form (.raw :: F) :=
  (lit .here (.there a)).conj (ep (.there x) .here)

theorem memRank (x a : R F) : formulaRank (mem x a) ≤ 18 := memPrice _ _

theorem epRank (x y : R F) : formulaRank (ep x y) ≤ 18 := by
  rw [ep,formulaRank_subst]
  decide +kernel

theorem pickRank (x a : R F) : formulaRank (pick x a) ≤ 18 :=
  max_le (by exact Nat.zero_le _) (epRank _ _)

private theorem pickAt (x a t : R F) :
    (pick x a).instantiateFreeTop (nm t) = (lit t a).conj (ep x t) := by
  unfold pick
  refine congrArg₂ Formula.conj rfl ?_
  simp only [ep,Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there i => cases i
  · funext s i
    cases i

variable {x y z a : R F}

theorem put (w : Deduction Γ (lit z a) 16000 d) (h : Deduction Γ (ep x z) 16000 d) :
    Deduction Γ (mem x a) 16000 (d+3) := by
  rw [memOpen]
  change Deduction Γ ((pick x a).existsFreeTop Kind.raw) 16000 (d+3)
  have body : Deduction Γ ((pick x a).instantiateFreeTop (nm z)) 16000 (d+2) := by
    rw [pickAt]
    have r := epRank x z
    have s : formulaRank (lit z a) = 0 := rfl
    exact (w.andI h).enlarge (by simp only [formulaRank,s]; omega) (by omega)
  obtain ⟨t,r,u⟩ := body
  refine ⟨.exI (pick x a) (nm z) t,?_,?_⟩
  · rw [rank_exI]
    exact max_le r ((Nat.add_le_add_right (max_le (by decide) (pickRank _ _)) 2).trans (by decide))
  · rw [height_exI]; omega

def composition (x y z : R F) := (ep x y).imp ((ep y z).imp (ep x z))

open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen

private theorem moveEp (x y : R F) : (ep x y).weakenFree Kind.raw =
    ep (.there x) (.there y) := by
  rw [Line.Gen.wk]
  simp only [ep,inst,Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there i => cases i
  · funext s i
    cases i

private theorem moveMem (x y : R F) : (mem x y).weakenFree Kind.raw =
    mem (.there x) (.there y) := by
  rw [Line.Gen.wk,mem,subst_quotientMember]
  rfl

theorem viaMember
    (c : Deduction (pick x a :: liftHyps .raw Γ)
      (composition (.there y) (.there x) .here) 16000 d)
    (h : Deduction Γ (ep y x) 16000 d)
    (w : Deduction Γ (mem x a) 16000 d) :
    Deduction Γ (mem y a) 16000 (d+12) := by
  rw [memOpen] at w
  let Δ := pick x a :: liftHyps .raw Γ
  have H : Deduction Δ (pick x a) 0 0 := .hyp .here
  have C : Deduction Δ (ep (.there y) (.there x)) 16000 (d+2) := by
    rw [← moveEp]
    exact (h.lift .raw).weaken _
  have r := epRank (.there x : R (.raw :: F)) .here
  have s : formulaRank (lit .here (.there a : R (.raw :: F))) = 0 := rfl
  have l : Deduction Δ (lit .here (.there a)) 16000 (d+4) := by
    unfold pick at H
    exact H.left.enlarge (by simp only [formulaRank,s]; omega) (by omega)
  have u : Deduction Δ (ep (.there x) .here) 16000 (d+4) := by
    unfold pick at H
    exact H.right.enlarge (by simp only [formulaRank,s]; omega) (by omega)
  have e : Deduction Δ (ep (.there y) .here) 16000 (d+5) := by
    unfold composition at c
    exact ((c.mp C).mp u).enlarge (by decide) (by omega)
  have q := put (l.enlarge le_rfl (Nat.le_succ _)) e
  rw [← moveMem] at q
  have t := Deduction.exE (q:=mem y a) (b:=pick x a) w q
  exact t.enlarge (by have a₁ := pickRank x a; have a₂ := memRank y a; omega) (by omega)

end Q5Bounds.Frontend.CodeInduction.Quot
end

/-! # Extensional transfer for the input check

The antecedent only tests guarded names. To extend the bisimulation we
need a match for each *literal* child. Hereditary induction supplies its
guard and the diagonal relation supplies its quotient membership. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (relation)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
open Source.Forcing.Realize.Critical
open ForcedFinish.Link (both)
open ForcedFinish.Link.Accept.Natural (same)
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

def col (x y : R F) : Form F :=
  ((lit .here (.there x)).imp (mem .here (.there y))).forallFreeTop Kind.raw

def merge (x y : R F) : Form F := (col x y).imp ((col y x).imp (ep x y))

variable {x y a : R F}

theorem childrenAt (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (h : Deduction Γ (guard (nm x)) 16000 0) :
    Deduction (liftHyps .raw Γ) ((lit .here (.there x)).imp (guard top)) 16000 66 := by
  have ind := Local.RankStep.hereditaryChildren small short
  unfold hereditary at ind
  have all : Deduction Γ (((lit .here (.there x)).imp (guard top)).forallFreeTop Kind.raw)
      16000 64 := by
    have p := ind.allE (nm x)
    change Deduction Γ ((guard (nm x)).imp
      (((lit .here (.there x)).imp (guard top)).forallFreeTop Kind.raw)) _ _ at p
    exact (p.mp h).enlarge (by exact of_decide_eq_true rfl) (by decide)
  exact (Local.Owner.opened all).enlarge (by exact of_decide_eq_true rfl) (by decide)

theorem matchColumn
    (step : Deduction (liftHyps .raw Γ) ((lit .here (.there x)).imp (guard top)) 16000 66)
    (diag : Deduction (liftHyps .raw Γ) (ep .here .here) 16000 14000)
    (test : Deduction (liftHyps .raw Γ) ((guard top).imp
      ((mem .here (.there x)).imp (mem .here (.there y)))) 16000 100) :
    Deduction Γ (col x y) 16000 14010 := by
  let Δ := lit .here (.there x : R (.raw :: F)) :: liftHyps .raw Γ
  have l : Deduction Δ (lit .here (.there x)) 0 0 := .hyp .here
  have g := (step.weaken _).mp l
  have m := put (d:=14001) (l.enlarge (by decide) (by decide)) (diag.weaken _)
  apply (((test.weaken _).mp g).mp m).intro.allI.enlarge
  · have p := memRank .here (.there y : R (.raw :: F))
    have q : formulaRank (lit .here (.there x : R (.raw :: F))) = 0 := rfl
    simp only [formulaRank,q]
    omega
  · decide

private theorem columns
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (hx : Deduction Γ (guard (nm x)) 16000 0)
    (hy : Deduction Γ (guard (nm y)) 16000 0)
    (diag : Deduction (liftHyps .raw Γ) (ep .here .here) 16000 14000)
    (h : Deduction Γ (same (nm x) (nm y)) 16000 0) :
    Deduction Γ (col x y) 16000 14010 ∧ Deduction Γ (col y x) 16000 14010 := by
  let p := mem .here (.there x : R (.raw :: F))
  let q := mem .here (.there y : R (.raw :: F))
  have rp : formulaRank p ≤ 18 := memRank _ _
  have rq : formulaRank q ≤ 18 := memRank _ _
  have rg : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have ht : Deduction (liftHyps .raw Γ)
      ((guard top).imp (both (p.imp q) (q.imp p))) 16000 2 := by
    change Deduction Γ (((guard top).imp
      (both (p.imp q) (q.imp p))).forallFreeTop Kind.raw) _ _ at h
    exact (Local.Owner.opened h).enlarge (by simp only [both,formulaRank,rg]; omega) le_rfl
  have g : Deduction (guard top :: liftHyps .raw Γ) (guard top) 0 0 := .hyp .here
  obtain ⟨l,r⟩ := ForcedFinish.Link.Convert.get (p:=p.imp q) (q:=q.imp p)
    (by simp only [both,formulaRank]; omega) ((ht.weaken _).mp g)
  exact ⟨matchColumn (childrenAt small short hx) diag
      (l.intro.enlarge (by simp only [formulaRank,rg]; omega) (by decide)),
    matchColumn (childrenAt small short hy) diag
      (r.intro.enlarge (by simp only [formulaRank,rg]; omega) (by decide))⟩

theorem byExtension
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (hx : Deduction Γ (guard (nm x)) 16000 0)
    (hy : Deduction Γ (guard (nm y)) 16000 0)
    (diag : Deduction (liftHyps .raw Γ) (ep .here .here) 16000 14000)
    (extension : Deduction Γ (merge y x) 16000 14000)
    (comp : Deduction (pick x a :: liftHyps .raw Γ)
      (composition (.there y) (.there x) .here) 16000 14000)
    (h : Deduction Γ (same (nm x) (nm y)) 16000 0)
    (w : Deduction Γ (mem x a) 16000 0) :
    Deduction Γ (mem y a) 16000 14024 := by
  obtain ⟨l,r⟩ := columns small short hx hy diag h
  unfold merge at extension
  exact viaMember (d:=14012) (comp.enlarge le_rfl (by decide))
    (((extension.mp r).mp l).enlarge (by decide) (by decide))
    (w.enlarge le_rfl (by decide))
end Q5Bounds.Frontend.CodeInduction.Quot
end

/-! # The closed extensionality sentence at the decoder input -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (relation)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
open Source.Forcing.Realize.Critical
open ForcedFinish.Link.Accept (transfer transferF)
open ForcedFinish.Link.Accept.Natural (same)
open ForcedFinish.Link (both)
open Q5Bounds.Q5.Lower.GraphKit (ambient)

namespace Input
def add (Γ : Assumptions F) : Assumptions (.raw :: F) := guard top :: liftHyps .raw Γ
abbrev Trip (F : Ctx) := Kind.raw :: Kind.raw :: Kind.raw :: F
abbrev X : R (Trip F) := .here
abbrev Y : R (Trip F) := .there .here
abbrev A : R (Trip F) := .there (.there .here)

def inside (Γ : Assumptions F) : Assumptions (Trip F) :=
  same (nm X) (nm Y) :: mem X A :: add (add (add Γ))

private theorem introAll {b : Form (.raw :: F)}
    (h : Deduction (add Γ) b k d) :
    Deduction Γ (((guard top).imp b).forallFreeTop Kind.raw)
      (max k (formulaRank ((guard top).imp b) + 2)) (d+2) := by
  unfold add at h
  exact h.intro.allI.enlarge (by omega) le_rfl

private theorem close
    (h : Deduction (inside Γ) (mem Y A) 16000 14024) :
    Deduction Γ (transfer F) 16000 14032 := by
  unfold inside at h
  have t := introAll (introAll (introAll h.intro.intro))
  refine t.enlarge ?_ le_rfl
  have m := memRank (X (F:=F)) A
  have n := memRank (Y (F:=F)) A
  have l : formulaRank (same (nm (X (F:=F))) (nm Y)) ≤ 80 := by
    have q := memRank .here (.there (X (F:=F)) : R (.raw :: Trip F))
    have r := memRank .here (.there (Y (F:=F)) : R (.raw :: Trip F))
    change formulaRank (((guard top).imp (both
      ((mem .here (.there X)).imp (mem .here (.there Y)))
      ((mem .here (.there Y)).imp (mem .here (.there X))))).forallFreeTop Kind.raw :
          Form (Trip F)) ≤ _
    simp only [formulaRank_all,both,formulaRank]
    have g : formulaRank (guard (top : Raw (.raw :: Trip F))) = 11 := rfl
    omega
  have g (G : Ctx) : formulaRank (guard (top : Raw (.raw :: G))) = 11 := rfl
  simp only [formulaRank,formulaRank_all,g]
  omega

theorem transferAt
    (small : (Trip F).length ≤ 20) (short : (inside Γ).length ≤ 20)
    (diag : Deduction (liftHyps .raw (inside Γ)) (ep .here .here) 16000 14000)
    (extension : Deduction (inside Γ) (merge Y X) 16000 14000)
    (comp : Deduction (pick X A :: liftHyps .raw (inside Γ))
      (composition (.there Y) (.there X) .here) 16000 14000) :
    Deduction Γ (transfer F) 16000 14032 := by
  apply close
  refine byExtension small short ?_ ?_ diag extension comp ?_ ?_
  · exact (Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  · exact (Deduction.hyp .here).enlarge (by decide) le_rfl
  · exact (Deduction.hyp (.there .here)).enlarge (by decide) le_rfl

theorem atSetup
    (diag : Deduction (liftHyps .raw (inside context)) (ep .here .here) 16000 14000)
    (extension : Deduction (inside context) (merge Y X) 16000 14000)
    (comp : Deduction (pick X A :: liftHyps .raw (inside context))
      (composition (.there Y) (.there X) .here) 16000 14000) :
    Deduction ForcedFinish.start (Line.read transferF Fin.elim0) 16384 16384 :=
  (Local.Vacant.closedAtSetup (p:=transferF)
    (transferAt (by decide) (by decide) diag extension comp)).enlarge (by decide) (by decide)

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
