import Q5Bounds.Q5.Lower.Frontend.CodePositiveLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeCheckChild

/-! # One guarded inductive set of literal numeral names suffices -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open Proof
open private renameExists renameGuard from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
open private rankBody shiftCover from Q5Bounds.Q5.Lower.Frontend.CodePositiveCover
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

variable {F G : Ctx} {Γ : Assumptions F} {d : Nat}

def closed (w : Raw F) := read (LaverWA0.VonNeumannArithmetic.inductiveSet 0)
  (fun _ : Fin 1 => w)

def slice (F : Ctx) : Form (.raw :: F) :=
  (guard top).conj ((closed top).conj (namesOnly top))

def omegaSet (F : Ctx) : Form F := (slice F).existsFreeTop Kind.raw

private theorem shiftNames (u : Variable F Kind.raw) :
    (namesOnly (.fvar u)).weakenFree Kind.raw = namesOnly (.fvar (.there u)) := by
  rw [namesOnly,weaken_forall]
  let ρ : VariableRenaming (.raw :: F) (.raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let τ : VariableRenaming (.num :: .raw :: F) (.num :: .raw :: .raw :: F) :=
    VariableRenaming.lift ρ
  have r : ((literal (F:=.raw :: F) .here).existsFreeTop Kind.num :
      Form (.raw :: F)).renameFree ρ = (literal .here).existsFreeTop Kind.num := by
    rw [renameExists]
    apply congrArg (Formula.existsFreeTop (σ:=language) Kind.num)
    exact congrArg₂ Formula.conj (renameGuard τ .here) rfl
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.imp rfl r

private theorem closedRank (w : Raw F) : formulaRank (closed w) ≤ 16000 :=
  (Line.read_rank (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) _).trans
    (by decide +kernel)

private theorem memberOf {x w : Raw F} (g : Deduction Γ (guard w) 32768 8)
    (c : Deduction Γ (closed w) 32768 8) (n : Deduction Γ (natural x) 0 0) :
    Deduction Γ (quotientMember x w) 32768 12 := by
  have arg : LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2) =
      SetArithmetic.rename (fun _ => 0) (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) := rfl
  unfold natural VonNeumannArithmetic.number at n
  have u := Line.CheckChild.applyAll (k:=32768) (by decide +kernel)
    (n.enlarge (Nat.zero_le _) le_rfl) g
  rw [Line.read_imp,arg,Line.read_rename,Line.CheckChild.atMem] at u
  have v := Line.CheckChild.hit u c
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by decide)

private theorem fromSet (i : Variable F Kind.raw)
    (g : Deduction Γ (guard (.fvar i)) 32768 4)
    (c : Deduction Γ (closed (.fvar i)) 32768 4)
    (s : Deduction Γ (namesOnly (.fvar i)) 32768 4) :
    Deduction Γ (coverage F) 65536 560 := by
  let Δ := natural top :: guard top :: liftHyps .raw Γ
  let w : Raw (.raw :: F) := .fvar (.there i)
  have g' := g.lift .raw
  have c' := c.lift .raw
  have s' := s.lift .raw
  rw [Line.Gen.wkGuard] at g'
  rw [closed,Line.Ground.shiftRead] at c'
  rw [shiftNames] at s'
  have m : Deduction Δ (quotientMember top w) 32768 12 :=
    memberOf (((g'.weaken _).weaken _).enlarge le_rfl (by decide))
      (((c'.weaken _).weaken _).enlarge le_rfl (by decide)) (.hyp .here)
  have a : Deduction Δ (namesOnly w) 32768 7 := (s'.weaken _).weaken _
  have rep : Deduction Δ (represents .here) 32768 540 := by
    apply (a.cut ((m.weaken _).cut (memberRep .here w (.there .here) .here))).enlarge
    · have r := namesRank w
      have b := Link.Accept.Rep.qrank top w
      have e := repRank (F:=.raw :: F) .here
      simp only [formulaRank]; omega
    · decide
  have u : Deduction (liftHyps .raw Γ) (coverBody F) 32768 542 := by
    apply rep.intro.intro.enlarge _ le_rfl
    have r := rankBody F
    simp only [coverBody,formulaRank] at r ⊢
    omega
  exact u.allI.enlarge (max_le (by decide) ((Nat.add_le_add_right (rankBody F) 2).trans
    (by decide))) (by decide)

private theorem atSet (Γ : Assumptions F) :
    Deduction (slice F :: liftHyps .raw Γ) ((coverage F).weakenFree Kind.raw) 65536 560 := by
  rw [shiftCover]
  have a : Deduction (slice F :: liftHyps .raw Γ) (slice F) 0 0 := .hyp .here
  have c := closedRank (top : Raw (.raw :: F))
  have s := namesRank (top : Raw (.raw :: F))
  apply fromSet .here
  · apply a.left.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega
  · apply a.right.left.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega
  · apply a.right.right.enlarge _ (by decide)
    simp only [formulaRank,rank_guard]; omega

/-- The representation proof uses only the inductive set and the
literal numeral description of its members. -/
theorem coverFromOmega (h : Deduction Γ (omegaSet F) (2^253) (2^253-1)) :
    Deduction Γ (coverage F) (2^253) (2^253) := by
  apply (Deduction.exE (b:=slice F) (q:=coverage F) h (atSet Γ)).enlarge _ (by decide)
  have c := closedRank (top : Raw (.raw :: F))
  have s := namesRank (top : Raw (.raw :: F))
  have r := rankBody F
  simp only [slice,coverage,formulaRank_all,formulaRank,rank_guard]
  omega

end Q5Bounds.Frontend.SetProof.Positive
end
