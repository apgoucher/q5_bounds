import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalMatch

/-! # Eliminating a guarded witness into a membership proof -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
namespace Natural
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

open private Accept.openPair from Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept

private theorem lifted {a b g : Form (.raw :: F)} {q : Form F}
    (ra : formulaRank a ≤ 512) (rb : formulaRank b ≤ 512)
    (rg : formulaRank g ≤ 512) (rq : formulaRank q ≤ 512)
    (h : Deduction (b :: a :: g :: liftHyps .raw Γ) (q.weakenFree Kind.raw) 32768 d) :
    Deduction (b :: a :: g :: liftHyps .raw (q.neg :: Γ)) .falsum 32768 (d+12) := by
  let Δ := b :: a :: g :: liftHyps .raw (q.neg :: Γ)
  have u : Deduction Δ (g.imp (a.imp (b.imp (q.weakenFree Kind.raw)))) _ _ :=
    ((((h.intro.intro.intro.weaken _).weaken g).weaken a).weaken b)
  have p := ((u.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).mp (.hyp .here)
  obtain ⟨t,tr,th⟩ := p
  refine ⟨.contradiction t (.hyp (.there (.there (.there .here)))),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank,Proof.formulaRank_weaken] at tr ⊢
    omega
  · simp only [Proof.height_contradiction,Proof.height]; omega

theorem deliver {a b : Form (.raw :: F)} {q : Form F}
    (ra : formulaRank a ≤ 512) (rb : formulaRank b ≤ 512) (rq : formulaRank q ≤ 512)
    (p : Deduction Γ (pick a b) 32768 d)
    (h : Deduction (b :: bind Γ a) (q.weakenFree Kind.raw) 32768 d) :
    Deduction Γ q 32768 (d+32) := by
  have r : formulaRank (pick a b) ≤ 32760 := by
    simp only [pick,quantified,both,Proof.formulaRank_all,formulaRank,rank_guard]
    omega
  have no := lifted ra rb (show formulaRank (guard (F:=.raw :: F) top) ≤ 512 from by
    rw [rank_guard]; decide) rq h
  have e := (p.weaken q.neg).cut (Accept.openPair (r.trans (by decide)) no)
  obtain ⟨t,tr,th⟩ := e
  refine ⟨.byContradiction t,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank] at tr ⊢
    omega
  · simp only [Proof.byContradiction,Proof.falseE,Proof.height]; omega

open private Line.Gen.wkGuard Line.Gen.wk Line.Gen.wkTerm from Q5Bounds.Q5.Lower.Frontend.CodeLineGen

def criterion (δ : Option (Raw F)) : Option (Form (.raw :: F)) :=
  δ.map (fun x => ((contains x).imp .falsum).imp
    (RawEventualHeredity.nameEquality top (old x)))

def shape (δ : Option (Raw F)) (x : Raw F) :=
  every (test (criterion δ) (contains x))

theorem shapeCost (δ : Option (Raw F)) (x : Raw F) :
    formulaRank (test (criterion δ) (contains x)) ≤ 200 := by
  have m : formulaRank (contains x) ≤ 18 := memPrice ..
  cases δ with
  | none =>
    change formulaRank ((contains x).imp .falsum) ≤ 200
    rw [formulaRank,formulaRank]; omega
  | some z =>
    have l : formulaRank (contains z) ≤ 18 := memPrice ..
    have e : formulaRank (RawEventualHeredity.nameEquality top (old z)) ≤ 18 := by
      have u := ambientCost (.eq 0 1) (SetArithmetic.two top (old z))
      exact u
    simp only [criterion,Option.map,test,iffAt,both,formulaRank]
    omega

theorem shiftShape (δ : Option (Raw F)) (x : Raw F) :
    (shape δ x).weakenFree Kind.raw = shape (δ.map old) (old x) := by
  cases δ with
  | none => exact shift .raw (empty 0) (fun _ : Fin 1 => x)
  | some z => exact shift .raw (successor 0 1) (SetArithmetic.two z x)

private theorem shiftMem (x y : Raw F) :
    (quotientMember x y).weakenFree Kind.raw = quotientMember (old x) (old y) :=
  by
    rw [Line.Gen.wk,subst_quotientMember]
    exact congrArg₂ quotientMember (Line.Gen.wkTerm _ x) (Line.Gen.wkTerm _ y)

def provided (δ : Option (Raw F)) (a : Raw F) :=
  pick (shape (δ.map old) top) (contains a)

theorem useWitness {δ : Option (Raw F)} {a y : Raw F}
    (t : Deduction Γ (transfer F) 32768 d)
    (ga : Deduction Γ (guard a) 32768 d)
    (gy : Deduction Γ (guard y) 32768 d)
    (u : Deduction Γ (provided δ a) 32768 d)
    (v : Deduction Γ (shape δ y) 32768 d) :
    Deduction Γ (quotientMember y a) 32768 (d+72) := by
  let c := shape (δ.map old) top
  let Δ := contains a :: bind Γ c
  have lift {p : Form F} (h : Deduction Γ p 32768 d) :
      Deduction Δ (p.weakenFree Kind.raw) 32768 (d+4) :=
    (((h.lift .raw).weaken _).weaken _).weaken _
  have r : formulaRank c ≤ 512 := by
    have z := shapeCost (δ.map old) (top : Raw (.raw :: F))
    simp only [c,shape,every,Proof.formulaRank_all,formulaRank,rank_guard]; omega
  apply deliver (a:=c) (b:=contains a) (d:=d+40) r
    ((memPrice ..).trans (by decide)) ((memPrice ..).trans (by decide))
    (u.enlarge le_rfl (by omega))
  rw [shiftMem]
  have tv := lift t
  have av := lift ga
  have yv := lift gy
  have sv := lift v
  rw [shiftTransfer] at tv
  rw [Line.Gen.wkGuard] at av yv
  rw [shiftShape] at sv
  have eq := matching (Γ:=Δ) (criterion (δ.map old))
    (x:=top) (y:=old y) (shapeCost ..) (shapeCost ..)
    ((Deduction.hyp (.there .here)).enlarge (Nat.zero_le _) (Nat.zero_le _)) sv
  exact (move (a:=old a) (x:=top) (y:=old y)
    (tv.enlarge le_rfl (show d+4 ≤ d+27 by omega))
    (av.enlarge le_rfl (by omega))
    ((Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) (Nat.zero_le _))
    (yv.enlarge le_rfl (by omega))
    ((Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)) eq).enlarge le_rfl (by omega)

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
