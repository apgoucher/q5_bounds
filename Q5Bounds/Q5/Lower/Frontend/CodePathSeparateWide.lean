import Q5Bounds.Q5.Lower.Frontend.CodePathSeparateTransfer

/-! The new finite graph has one more raw name. Rebudget the final
child-recognition step by two units, leaving the public bill unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.PathSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up litRank)
open Compose (atRaw rConj rIff)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
open RawSeparate (atArg argShift)
open RawCollect (Inputs guardRank)
open private fwd iffIntro raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {δ : Nat} {F G : Ctx} {Γ : Assumptions F} {k n d : Nat}
  {x y a b t : Idx F} {l : C F} {P : HF.Formula (n+1)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (packet memberAt lowerRank)

/-! ## Quotient membership -/

open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
open RawSeparate (matrix selectArg slots readAt)
open SetProof.Order (EqEnv)

open Local.RankStep (guardedChildren progressiveChildren)
open private Q5Bounds.Frontend.SetProof.PathSeparate.supply from Q5Bounds.Q5.Lower.Frontend.CodePathSeparateTransfer

private theorem childrenWide (small : F.length ≤ 21) (short : Γ.length ≤ 20) :
    Deduction Γ (hereditary (guardedChildren F)) 100 64 := by
  have law : Deduction Γ ((progressive (guardedChildren F)).imp
      (hereditary (guardedChildren F))) 100 63 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have e : formulaRank (guardedChildren F) = 15 := rfl
      rw [e]
      omega
    · rw [height_hereditaryInduction]
      omega
  exact law.mp progressiveChildren

private theorem liveChildWide (small : F.length ≤ 21) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 0)
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) : Deduction Γ (guard (nm t)) (5961+4*δ) 68 := by
  have ind := childrenWide (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 66 := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm t)).mp m).enlarge _ le_rfl
  apply max_le le_rfl _
  exact Nat.le_trans (of_decide_eq_true rfl) (Nat.le_add_right 5961 _)

private theorem transferWide (p : depth P ≤ (1000+δ))
    (laws : RawSeparate.Laws Γ d) (le : d ≤ 15000)
    (small : F.length ≤ 21) (short : Γ.length ≤ 20)
    (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) (e : Deduction Γ (ep x t) 100 1) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ t)) (32768+4*δ) (27074+12*δ) ∧
    Deduction Γ ((atArg P σ t).imp (atArg P σ x)) (32768+4*δ) (27074+12*δ) := by
  have v := liveChildWide small short ga.proof m
  exact agreement p (Q5Bounds.Frontend.SetProof.PathSeparate.supply (δ:=δ) laws le σ (fun j => (hσ j).proof)
    (gx.proof.enlarge le_rfl (by omega)) (v.enlarge le_rfl (by omega)) e)

section
variable (p : depth P ≤ (1000+δ))
  (laws : RawSeparate.Laws Γ d) (le : d+3 ≤ 15000)
  (small : F.length+1 ≤ 21) (short : Γ.length+2 ≤ 20)
  (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
  (r : Ref Γ (owner P σ a b))

include p laws le small short ga gx hσ r

theorem outgoingWide :
    Deduction Γ ((mem x b).imp (target P σ a x)) (32768+4*δ) (27089+12*δ) := by
  let q := mem x b
  let Δ := Quot.pick x b :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (mem x b) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  obtain ⟨l,y⟩ := fromPoint p j m
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x b)
  have t := transferWide p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) l e
  have a' := (t.2.mp y).enlarge (show _ ≤ (32768+4*δ) from by omega) (show _ ≤ (27080+12*δ) from by omega)
  have b' := put (δ:=δ) a x (l.enlarge (by omega) (by omega)) e
  have u : Deduction Δ ((target P σ a x).weakenFree Kind.raw) (32768+4*δ) (27084+12*δ) := by
    change Deduction Δ (both ((mem x a).weakenFree Kind.raw)
      ((atArg P σ x).weakenFree Kind.raw)) _ _
    rw [argShift]
    refine (bothAt (δ:=δ) ?_ ((argRank p _ _).trans (by omega)) b' a').enlarge le_rfl (by omega)
    rw [formulaRank_weaken]
    exact (memRank ..).trans (by omega)
  rw [memOpen] at g
  apply (g.exE (q:=target P σ a x) (b:=Quot.pick x b) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x b
  have k := memRank x b
  simp only [q,formulaRank]; omega

theorem incomingWide :
    Deduction Γ ((target P σ a x).imp (mem x b)) (32768+4*δ) (27089+12*δ) := by
  let q := target P σ a x
  let Δ := Quot.pick x a :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (target P σ a x) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  obtain ⟨h₁,h₂⟩ := ForcedFinish.Link.Convert.get (p:=mem x a) (q:=atArg P σ x)
    (show formulaRank (target P σ a x)+16 ≤ (32768+4*δ) from
      (Nat.add_le_add_right (targetRank p σ a x) 16).trans (by omega)) g
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x a)
  have t := transferWide p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) (m.enlarge (by omega) (by decide)) e
  have z := (h₂.lift .raw).weaken (Quot.pick x a)
  rw [argShift] at z
  have l := pointIn p j m ((t.1.mp z).enlarge (by omega) (by omega))
  have u := put (δ:=δ) b x l e
  rw [memOpen] at h₁
  apply (h₁.exE (q:=mem x b) (b:=Quot.pick x a) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x a
  have k := memRank x b
  simp only [q,formulaRank]; omega

end

end Q5Bounds.Frontend.SetProof.PathSeparate
end
