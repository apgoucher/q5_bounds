import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalWitness
import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptReject
import Q5Bounds.Q5.Lower.Frontend.CodeCalibrate

/-! # Separating zero from a genuine predecessor in the induction step -/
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
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open private Root.sym Root.Eqn from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open Root (zero succ)
open RawEventualStage (numeralLaw)

open private Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
namespace Natural
abbrev I := Kind.num :: Kind.raw :: base
abbrev J := Kind.num :: I
abbrev A : Raw I := .fvar (.there .here)
abbrev B : Raw J := .fvar (.there (.there .here))
abbrev zeroCase := Formula.equal (number (F:=I) .here) zero :: inductionScope
abbrev current : Variable J Kind.num := .there .here
abbrev nextCase := Formula.equal (number current) (succ (number .here)) ::
    liftHyps .num (Root.hasPred .here :: inductionScope)

def inductionLaw : Ref inductionScope (numeralLaw _) :=
  .there (.there (Numeric.shift .num (.there (.there (Numeric.shift .raw law)))))

def previousLaw : Ref nextCase (numeralLaw _) :=
  .there (Numeric.shift .num (.there inductionLaw))

def previousGuard : Ref nextCase (guard (name current)) :=
  .there (Numeric.shift .num (.there (.there .here)))

private theorem prevEq :
    Root.Eqn nextCase (succ (number .here)) (number current) 2 :=
  Root.sym ((Deduction.hyp .here).enlarge (by decide) le_rfl : Root.Eqn nextCase (number current) (succ (number .here)) 0)

theorem smaller : Deduction nextCase (numLess (number .here) (number current)) 32 10 := by
  let p := (numLess (number (F:=Kind.num::J) (.there .here)) top).abstractFreeTop
  have m : Deduction nextCase (p.instantiateTop (succ (number .here))) 8 8 := Root.ltSucc (number (F:=J) .here)
  apply (prevEq.eqSubstBound p m).enlarge <;> decide +kernel

theorem smallGuard : Deduction nextCase (guard (name .here)) 512 512 := by
  apply (cutDown .here current previousLaw previousGuard smaller).enlarge <;> exact of_decide_eq_true rfl

private theorem belongsPrice : formulaRank belongs ≤ 64 :=
  (Line.read_rank _ _).trans (by decide)

private theorem ordinary : belongs = quotientMember (name .here) A := by
  rw [belongs,read_ambient]; rfl

theorem prior : Deduction nextCase (quotientMember (name .here) B) 512 512 := by
  let p : Form J := (numLess top (number current)).imp (Numeric.keep .num belongs)
  have t : Ref (Root.hasPred .here :: inductionScope) (p.forallFreeTop Kind.num) := .there .here
  let Δ := Root.hasPred .here :: inductionScope
  have use : Deduction (liftHyps .num Δ) p 512 2 := by
    let u : Proof Δ (p.forallFreeTop Kind.num) := .hyp t
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · rw [Proof.rank_allEHere,Proof.rank_lift]
      have ur : u.rank = 0 := rfl
      have r := belongsPrice
      rw [show formulaRank p = max 0 (formulaRank (Numeric.keep .num belongs) + 1) + 1 from rfl,
        Numeric.keep_rank]
      omega
    · rw [Proof.height_allEHere,Proof.height_lift]
      exact le_rfl
  have r : Numeric.keep .num belongs = quotientMember (name .here) B := by
    rw [ordinary,Numeric.keep]
    let ρ : VariableRenaming I J := VariableRenaming.lift (VariableRenaming.weaken Kind.num)
    let σ : Actual I J := fun i => .fvar (ρ i)
    have move : (quotientMember (name .here) A).renameFree ρ =
        inst (quotientMember (name .here) A) σ :=
      (@Formula.substituteMapped_of_renaming language [] I J (@ρ)
        (quotientMember (name (F:=I) .here) A)).symm
    rw [move,subst_quotientMember]
    rfl
  rw [← r]
  let c := Formula.equal (number current) (succ (number (F:=J) .here))
  have a : Deduction nextCase p 512 3 := use.weaken c
  apply (a.mp smaller).enlarge <;> decide

private theorem transport (a : Variable F Kind.raw) (x y : Root.Num F)
    (e : Root.Eqn Γ x y 2) (h : Deduction Γ (quotientMember (nu x) (.fvar a)) 32768 32768) :
    Deduction Γ (quotientMember (nu y) (.fvar a)) 32768 32770 := by
  let p := quotientMember (name (F:=Kind.num::F) .here) (.fvar (.there a))
  have eq (u : Root.Num F) : p.instantiateFreeTop u = quotientMember (nu u) (.fvar a) :=
    subst_quotientMember _ _ (VariableSubstitution.instantiateFreeTop u)
  rw [← eq y]
  rw [← eq x] at h
  obtain ⟨a',ar,ah⟩ := e
  obtain ⟨b,br,bh⟩ := h
  refine ⟨a'.eqSubst p b,?_,?_⟩
  · rw [Proof.rank_eqSubst]
    have z : formulaRank p ≤ 18 := memPrice _ _
    omega
  · rw [Proof.height_eqSubst]; omega

private theorem fromZero (h : Deduction zeroCase (quotientMember (nu zero) A) 32768 32768) :
    Deduction zeroCase belongs 32768 32770 := by
  have e : Root.Eqn zeroCase (number .here) zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  rw [ordinary]
  exact transport (.there .here) _ _ (Root.sym e) h

private theorem fromNext
    (h : Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768) :
    Deduction nextCase (belongs.weakenFree Kind.num) 32768 32770 := by
  rw [belongs,read_ambient,Natural.shift]
  exact transport (.there (.there .here)) _ _ prevEq h

theorem split
    (u : Deduction zeroCase (quotientMember (nu zero) A) 32768 32768)
    (v : Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768) :
    Deduction inductionScope belongs 65536 65536 := by
  let c := Formula.equal (number current) (succ (number (F:=J) .here))
  have s : Deduction (Root.hasPred .here :: inductionScope) belongs 32768 32774 := by
    apply (Deduction.exE (b:=c) (q:=belongs) (.hyp .here) (fromNext v)).enlarge
    · have r := belongsPrice
      have l : formulaRank c = 0 := rfl
      omega
    · decide
  obtain ⟨p,pr,ph⟩ := Root.predecessor (Γ:=inductionScope) .here
  obtain ⟨a,ar,ah⟩ := fromZero u
  obtain ⟨b,br,bh⟩ := s
  refine ⟨p.orE a b,?_,?_⟩
  · simp only [Proof.orE,Proof.rank]
    have r := belongsPrice
    have l : formulaRank (Root.hasPred (F:=I) .here) = 0 := rfl
    simp only [formulaRank,l]
    omega
  · simp only [Proof.orE,Proof.height]; omega

def closedF : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (successor 1 0) (.mem 0 2))))

def closed (a : Raw F) := ambient closedF (fun _ => a)
def full (a : Raw F) := both (provided none a) (closed a)

private theorem facts : Deduction inductionScope (full A) 32768 8 := by
  have h : Deduction classScope (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v)) 0 0 :=
    .hyp .here
  rw [read_ambient] at h
  have p := h.lift .num
  rw [Natural.shift] at p
  exact ((p.weaken _).weaken _).enlarge (by decide) (by decide)

private theorem fullRank : formulaRank (full A) + 16 ≤ 32768 := by
  have e := ambientCost (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (fun _ : Fin 1 => A)
  exact (Nat.add_le_add_right e 16).trans (by decide +kernel)

private theorem startZero : Deduction zeroCase (provided none A) 32768 20 := by
  have r := fullRank
  have u := (Convert.get (p:=provided none A) (q:=closed A) r facts).1
  exact (u.weaken _).enlarge le_rfl (by decide)

private theorem startNext : Deduction nextCase (provided (some (name .here)) B) 32768 600 := by
  have r := fullRank
  have u := (Convert.get (p:=provided none A) (q:=closed A) r facts).2
  have a := (u.weaken (Root.hasPred .here)).lift .num
  rw [closed,Natural.shift] at a
  have c : Deduction nextCase (closed B) 32768 512 :=
    (a.weaken _).enlarge le_rfl (by decide)
  unfold closed closedF at c
  have y := specialise _ _ (name .here) (by decide +kernel) c (smallGuard.enlarge (by decide) le_rfl)
  change Deduction nextCase ((quotientMember (name .here) B).imp
    (provided (some (name .here)) B)) _ _ at y
  exact (y.mp prior).enlarge (by decide) (by decide)

private theorem keepTransfer (t : Deduction start (transfer base) 16384 16384) :
    Deduction inductionScope (transfer I) 32768 16400 := by
  have u := t.lift .raw
  rw [shiftTransfer] at u
  have v : Deduction classScope (transfer _) 16384 16387 :=
    (u.weaken _).weaken _
  have w := v.lift .num
  rw [shiftTransfer] at w
  exact ((w.weaken _).weaken _).enlarge (by decide) (by decide)

def zeroProperty := Line.read (empty 0) (fun _ : Fin 1 => (nu zero : Raw I))
def successorProperty := Line.read (successor 0 1)
    (SetArithmetic.two (name (F:=J) .here) (nu (succ (number .here))))

private theorem zeroHit (e : Deduction zeroCase zeroProperty 8192 8192)
    (t : Deduction inductionScope (transfer I) 32768 16400) :
    Deduction zeroCase (quotientMember (nu zero) A) 32768 32768 := by
  have N : Ref zeroCase (numeralLaw _) := .there inductionLaw
  have g : Ref zeroCase (guard A) :=
    .there (.there (.there (Numeric.shift .num (.there .here))))
  rw [zeroProperty,read_ambient] at e
  apply (useWitness (δ:=none) (a:=A) (y:=nu zero)
    ((t.weaken _).enlarge le_rfl (show 16401 ≤ 18000 by decide))
    ((Deduction.hyp g).enlarge (by decide) (by decide))
    ((Calibrate.guard_zero N).enlarge (by decide) (by decide +kernel))
    (startZero.enlarge le_rfl (by decide))
    (e.enlarge (by decide) (by decide))).enlarge le_rfl (by decide)

private theorem nextHit (e : Deduction nextCase successorProperty 8192 8192)
    (t : Deduction inductionScope (transfer I) 32768 16400) :
    Deduction nextCase (quotientMember (nu (succ (number .here))) B) 32768 32768 := by
  have g : Ref inductionScope (guard A) :=
    .there (.there (Numeric.shift .num (.there .here)))
  have p₀ : Ref (Root.hasPred .here :: inductionScope) (guard A) := .there g
  have b : Ref nextCase (guard B) := .there (Numeric.shift .num p₀)
  rw [successorProperty,read_ambient] at e
  have a := (t.weaken (Root.hasPred .here)).lift .num
  rw [shiftTransfer] at a
  let p := (guard (name (F:=Kind.num::J) .here)).abstractFreeTop
  have y := (Deduction.hyp (Γ:=nextCase) (p:=Formula.equal (number current) (succ (number .here)))
    .here).eqSubstBound p (.hyp previousGuard)
  apply (useWitness (δ:=some (name .here)) (a:=B) (y:=nu (succ (number .here)))
    ((a.weaken _).enlarge le_rfl (show 16403 ≤ 18000 by decide))
    ((Deduction.hyp b).enlarge (by decide) (by decide))
    (y.enlarge (by decide +kernel) (by decide))
    (startNext.enlarge le_rfl (by decide))
    (e.enlarge (by decide) (by decide))).enlarge le_rfl (by decide)

theorem fromNumerals (z : Deduction zeroCase zeroProperty 8192 8192)
    (s : Deduction nextCase successorProperty 8192 8192)
    (t : Deduction start (Line.read transferF Fin.elim0) 16384 16384) :
    Deduction inductionScope belongs 65536 65536 := by
  rw [read_ambient] at t
  exact split (zeroHit z (keepTransfer t)) (nextHit s (keepTransfer t))

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
