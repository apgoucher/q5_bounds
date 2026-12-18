import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryOpen
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBack

/-! # The exact entry equivalence for the collected graph

A guarded pair is an entry precisely when its coordinates are equivalent
to those of an actual edge out of a literal member of the domain. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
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

open private iffIntro from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
open RawCollect (guardRank)

structure Available (Γ : Assumptions F) (g : C F) (a b : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ (20000+d)
  ga : Deduction Γ (guard (nm a)) 100 (10+d)
  s : D Γ (safe g a b) (20000+d)
  c : D Γ (coverage g a b) (20000+d)
  f : D Γ (functionalAt g) (20000+d)

theorem rCov (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (coverage g a b).renameFree ρ = coverage (ρ g) (ρ a) (ρ b) := by
  rw [coverage,rename_forall,rImp,rInside]; rfl

theorem Available.weaken (h : Available Γ g a b d) (q : Form F) :
    Available (q :: Γ) g a b (d+1) :=
  ⟨h.l.weaken q,h.ga.weaken q,h.s.weaken q,h.c.weaken q,h.f.weaken q⟩

theorem Available.lift (h : Available Γ g a b d) :
    Available (liftHyps .raw Γ) (up g) (up a) (up b) (d+1) := by
  refine ⟨h.l.lift .raw,h.ga.lift .raw,?_,?_,?_⟩
  · have i := h.s.lift .raw
    rw [Compose.weaken,rSafe] at i
    exact i
  · have i := h.c.lift .raw
    rw [Compose.weaken,rCov] at i
    exact i
  · have i := h.f.lift .raw
    rw [Compose.weaken,rFunctional] at i
    exact i

private theorem fromRoster {R S T : Form F} (p : Deduction Γ (R.conj (S.conj T)) 0 0)
    (r : formulaRank (R.conj (S.conj T)) ≤ 160) : D Γ S 20000 ∧ D Γ T 20000 := by
  have hS := p.right.left
  have hT := p.right.right
  simp only [formulaRank] at r
  exact ⟨hS.enlarge (by simp only [formulaRank,K]; omega) (by decide),
    hT.enlarge (by simp only [formulaRank,K]; omega) (by decide)⟩

theorem available : Available opened (up classKey) (up .here) .here 0 := by
  have q : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  have w : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have m : Deduction Local.GraphDomain.scope Local.eligible 100 2 :=
    w.right.left.enlarge (by decide +kernel) le_rfl
  obtain ⟨h,i⟩ := fromRoster q (rosterRank classKey .here)
  exact ⟨fun p hp => ((setupInputs.push .raw (roster classKey .here)).laws p hp).enlarge
    le_rfl (by decide), ((m.lift .raw).weaken _).enlarge le_rfl (by decide),h,i,functionalOpened⟩

def law (g : C F) (a b : Idx F) : Form F :=
  let x : Idx (.raw :: F) := .here
  let val := (J (up (up b)) (up x) .here).iff (stored (up (up g)) (up (up a)) (up x) .here)
  ((guard top).imp (((guard top).imp val).forallFreeTop Kind.raw)).forallFreeTop Kind.raw

theorem atNames (r : Available Γ g a b d) (rd : d ≤ 64)
    (small : F.length ≤ 16) (short : Γ.length ≤ 15)
    (hx : H Γ x 100) (hy : H Γ y 100) :
    D Γ ((J b x y).iff (stored g a x y)) 50004 := by
  have q := r.weaken (J b x y)
  have t := front (g:=g) (a:=a) (b:=b) (x:=x) (y:=y) q.l (by omega) small (by simp only [List.length_cons]; omega)
    (q.ga.enlarge (by decide) (by omega)) (q.s.enlarge le_rfl (by omega))
    ((hx.weaken _).enlarge le_rfl (by decide))
    ((hy.weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have w := r.weaken (stored g a x y)
  have m := back (g:=g) (a:=a) (b:=b) (x:=x) (y:=y) w.l (by omega) small (by simp only [List.length_cons]; omega)
    (w.ga.enlarge le_rfl (by omega)) (w.c.enlarge le_rfl (by omega))
    (w.f.enlarge le_rfl (by omega)) ((hx.weaken _).enlarge le_rfl (by decide))
    ((hy.weaken _).enlarge le_rfl (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (iffIntro t.intro m.intro).enlarge _ (by decide)
  have i := rankJ b x y
  have j := rankStored g a x y
  simp only [formulaRank,K]; omega

theorem universal (r : Available Γ g a b 0)
    (small : F.length ≤ 14) (short : Γ.length ≤ 13) : D Γ (law g a b) 50010 := by
  let x : Idx (.raw :: F) := .here
  have v := (r.lift.weaken (guard top)).lift.weaken (guard top)
  have p := atNames (x:=up x) (y:=.here) v (by decide)
    (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply p.intro.allI.intro.allI.enlarge _ (by decide)
  have i := rankJ (up (up b)) (up x) .here
  have j := rankStored (up (up g)) (up (up a)) (up x) .here
  simp only [formulaRank,formulaRank_all,guardRank,K]; omega

theorem entryLaw : D opened (law (up classKey) (up .here) .here) 50010 :=
  universal available (by decide +kernel) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
