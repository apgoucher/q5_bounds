import Q5Bounds.Q5.Lower.Frontend.CodeUnionOwner
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveQuot
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalWitness

/-! # Lifting literal grandchildren to guarded quotient membership -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawUnion
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical.Local.RankStep (S B D T)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open ForcedFinish.Link (both quantified)
open private Quot.moveMem Quot.moveEp from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

theorem pairIntro {P Q : Form F} (h : formulaRank P ≤ 512) (k : formulaRank Q ≤ 512)
    (a : Deduction Γ P 32768 d) (b : Deduction Γ Q 32768 d) :
    Deduction Γ (both P Q) 32768 (d+4) := by
  have r : Deduction (P.imp (Q.imp .falsum) :: Γ) (P.imp (Q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (a.weaken _)).mp (b.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem freshWitness {P : Form (.raw :: F)} {Ξ : Assumptions (.raw :: F)}
    (h : formulaRank P ≤ 512) (g : Deduction Ξ (guard top) 32768 d)
    (a : Deduction Ξ P 32768 d) :
    Deduction Ξ ((quantified P).weakenFree Kind.raw) 32768 (d+4) := by
  let test := (guard (top : Raw (.raw :: F))).imp (P.imp .falsum)
  let no := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  have c : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have t : Deduction (no :: Ξ) test 32768 1 := by
    let r : Proof (no :: Ξ) no := .hyp .here
    refine ⟨Proof.allEHere (p:=test) r,?_,?_⟩
    · have z : r.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,c]; omega
    · rw [height_allEHere]; exact le_rfl
  apply ((t.mp (g.weaken _)).mp (a.weaken _)).intro.enlarge
  · simp only [no,test,formulaRank_weaken,formulaRank_all,formulaRank,c]; omega
  · omega

def joined (z a : Idx F) : Form F :=
  ForcedFinish.Link.Accept.pick (mem .here (up a)) (mem (up z) .here)

theorem moveJoined (z a : Idx F) :
    (joined z a).weakenFree Kind.raw = joined (up z) (up a) :=
  ForcedFinish.Link.Accept.Natural.shift Kind.raw
    (VonNeumannArithmetic.ex (VonNeumannArithmetic.andF (.mem 0 2) (.mem 1 0)))
    (SetArithmetic.two (nm z) (nm a))

theorem joinedRank (z a : Idx F) : formulaRank (joined z a) ≤ 80 := by
  have c : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have l := memRank .here (up a)
  have r := memRank (up z) .here
  simp only [joined,ForcedFinish.Link.Accept.pick,quantified,both,formulaRank_all,formulaRank,c]
  omega

theorem takePick {u : Form F} (r : formulaRank u ≤ 256)
    (m : Deduction Γ (mem z b) 32768 d)
    (k : Deduction (Quot.pick z b :: liftHyps .raw Γ) (u.weakenFree Kind.raw) 32768 d) :
    Deduction Γ u 32768 (d+4) := by
  rw [memOpen] at m
  apply (m.exE (q:=u) (b:=Quot.pick z b) k).enlarge
  · have t := pickRank z b; omega
  · omega

theorem litOfPick (i : Ref Γ ((lit t b).conj (ep z t))) :
    Deduction Γ (lit t b) 100 1 := by
  have d := Deduction.hyp i
  apply d.left.enlarge _ le_rfl
  have r := epRank z t
  have l : formulaRank (lit t b) = 0 := rfl
  simp only [formulaRank,l]; omega

theorem eqOfPick (i : Ref Γ ((lit t b).conj (ep z t))) :
    Deduction Γ (ep z t) 100 1 := by
  have d := Deduction.hyp i
  apply d.right.enlarge _ le_rfl
  have r := epRank z t
  have l : formulaRank (lit t b) = 0 := rfl
  simp only [formulaRank,l]; omega

theorem pathJoined (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (p : Merge.pairs Γ 140) (g : Ref Γ (guard (nm a)))
    (h : Deduction Γ (path t a) 100 5) (e : Deduction Γ (ep z t) 100 1) :
    Deduction Γ (joined z a) 32768 14015 := by
  let b := (lit .here (up a)).conj (lit (up t) .here)
  let Δ := b :: liftHyps .raw Γ
  have d : Deduction Δ b 0 0 := .hyp .here
  have v := Diagonal.reflexive (Γ:=Δ) .here
    (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    (((Merge.liftPairs .raw p).weaken _).enlarge le_rfl (by decide))
  have e' : Deduction Δ (ep (up z) (up t)) 100 3 := by
    rw [← Quot.moveEp]
    exact (e.lift .raw).weaken _
  have l := Quot.put (z:=.here) (a:=up a) (d:=14000)
    (d.left.enlarge (of_decide_eq_true rfl) (by decide)) v
  have r := Quot.put (z:=up t) (a:=.here) (d:=14000)
    (d.right.enlarge (of_decide_eq_true rfl) (by decide)) (e'.enlarge (by decide) (by decide))
  have bothAt := pairIntro ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
    (l.enlarge (by decide) le_rfl) (r.enlarge (by decide) le_rfl)
  have ga : Deduction Δ (guard (nm (up a))) 100 2 := by
    have u := ((Deduction.hyp g).lift .raw).weaken b
    exact u.enlarge (by decide) le_rfl
  have live := childGuard (w:=.here) (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega) ga
    (d.left.enlarge (of_decide_eq_true rfl) le_rfl)
  have body : Deduction Δ ((joined z a).weakenFree Kind.raw) 32768 14011 := by
    refine freshWitness ?_ (live.enlarge (by decide) (by decide)) bothAt
    have c := memRank .here (up a)
    have u := memRank (up z) .here
    simp only [both,formulaRank]; omega
  apply (h.exE (q:=joined z a) body).enlarge
  · have r := joinedRank z a
    have s : formulaRank b ≤ 5 := of_decide_eq_true rfl
    change max 100 (max 32768 (max (formulaRank b) (formulaRank (joined z a)+1)+4)) ≤ 32768
    omega
  · decide

abbrev CtxZ : Ctx := Kind.raw :: B
abbrev Z : Idx CtxZ := .here
abbrev A : Idx CtxZ := .there (.there .here)
abbrev H : Idx CtxZ := .there .here
abbrev candidate := guard top :: liftHyps .raw scope

theorem atCandidate : Merge.pairs candidate 114 :=
  Quot.Input.pairsAdd ((Merge.liftPairs .raw (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken owner)

theorem outgoing : Deduction candidate ((mem Z H).imp (joined Z A)) 32768 14020 := by
  let Δ := mem Z H :: candidate
  let Ξ := Quot.pick Z H :: liftHyps .raw Δ
  have p : Merge.pairs Ξ 117 :=
    (Merge.liftPairs .raw (atCandidate.weaken (mem Z H))).weaken _
  have i : Ref Ξ ((lit .here (up H)).conj (ep (up Z) .here)) := .here
  have j : Ref Ξ (law (up A) (up H)) := .there (.there (.there .here))
  have l := takePath j (litOfPick i)
  have g : Ref Ξ (guard (nm (up A))) := .there (.there (.there (.there .here)))
  have s := pathJoined (by decide) (by decide) (p.enlarge le_rfl (by decide)) g l (eqOfPick i)
  rw [← moveJoined] at s
  have b := takePick (b:=H) (z:=Z) (u:=joined Z A) (d:=14015)
    ((joinedRank ..).trans (by decide)) ((Deduction.hyp .here).enlarge (by decide)
      (by decide)) s
  apply b.intro.enlarge _ le_rfl
  have a := joinedRank Z A
  have c := memRank Z H
  simp only [formulaRank]; omega

end Q5Bounds.Frontend.SetProof.RawUnion
end
