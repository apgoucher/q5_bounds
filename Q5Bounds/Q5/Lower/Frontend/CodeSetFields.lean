import Q5Bounds.Q5.Lower.Frontend.CodeCalibrateReturn
import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase
import Q5Bounds.Q5.Lower.Frontend.CodeLinkKeep
import Q5Bounds.Q5.Lower.Frontend.CodeSetReplay

noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open CodeInduction CodeInduction.ForcedFinish
open CodeInduction.Line (read)
open SetArithmetic (rename two two_map)
open private ForcedFinish.Fact ForcedFinish.Fact.mk ForcedFinish.Fact.parts ForcedFinish.Fact.proof
  ForcedFinish.covers from Q5Bounds.Q5.Lower.Frontend.CodeForceVerify
open private ForcedFinish.price_attached from Q5Bounds.Q5.Lower.Frontend.CodeForceApply
open private ForcedFinish.condRank from Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish
open private Calibrate.carryGuard from Q5Bounds.Q5.Lower.Frontend.CodeCalibrateReturn

abbrev atFields := Link.args field (name z)
abbrev afterSetup := localΓ Line.acceptable (laws (attached Link.kept))

/-- Data used by both the progress lemma and the readout lemma. -/
def common : List (HF.Formula 12) :=
  [Link.dataF, rename (two 0 1) (.mem 0 1), rename (two 8 3) (.mem 0 1),
    rename (two 9 3) (.mem 0 1), rename (two 10 3) (.mem 0 1)]

variable {Γ : Assumptions Env}

private theorem splitFact {p q : Form Env} {d : Nat}
    (h : ForcedFinish.Fact Γ (p.conj q) (2^256) d) :
    ForcedFinish.Fact Γ p (2^256) (d+1) ∧ ForcedFinish.Fact Γ q (2^256) (d+1) :=
  ForcedFinish.Fact.parts h

private theorem takeFact {p : Form Env} {d : Nat}
    (h : ForcedFinish.Fact Γ p (2^256) d) (inc : d ≤ 12) : Deduction Γ p (2^256) 12 :=
  (ForcedFinish.Fact.proof h).enlarge le_rfl inc

private theorem paidLaw {B : HF.Formula 1} {links : Form Env}
    (hl : Ref Γ (certificate B links)) (bound : Line.Ground.allCost B + 1 ≤ 2^256)
    (cap : formulaRank links + 2 ≤ 2^256) :
    ForcedFinish.Fact Γ (certificate B links) (2^256) 0 :=
  ForcedFinish.Fact.mk ((Deduction.hyp hl).enlarge (Nat.zero_le _) le_rfl)
    (certificate_rank (by decide) bound cap)

private theorem paidKept {links : Form Env} (hl : Ref Γ (laws (attached links)))
    (cap : formulaRank links + 2 ≤ 2^256) :
    ForcedFinish.Fact Γ (laws (attached links)) (2^256) 0 :=
  paidLaw (B := Line.acceptable) hl (ForcedFinish.covers Line.acceptable_depth)
    (ForcedFinish.price_attached cap)

private theorem paidCond (hc : Ref Γ condition) : ForcedFinish.Fact Γ condition (2^256) 0 :=
    ForcedFinish.Fact.mk ((Deduction.hyp hc).enlarge (Nat.zero_le _) le_rfl)
      ((Nat.add_le_add_right ForcedFinish.condRank 2).trans (by decide +kernel))

private theorem givenGuards (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ i, Deduction Γ (guard (field i)) (2^256) 12) := by
  have h := paidKept hl Link.keptRank
  have c := paidCond hc
  have g₀ := (splitFact c).1
  have i := (splitFact h).1
  have t := (splitFact h).2
  have a := (splitFact t).1
  have t := (splitFact t).2
  have s := (splitFact t).1
  have t := (splitFact t).2
  have gs := (splitFact (splitFact (splitFact t).2).2).2
  have g₁ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₂ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₃ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₄ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₅ := (splitFact gs).1
  have gs := (splitFact gs).2
  have g₆ := (splitFact gs).1
  have g₇ := (splitFact gs).2
  intro j
  repeat' first | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  · exact takeFact g₀ (by decide)
  · exact takeFact g₁ (by decide)
  · exact takeFact g₂ (by decide)
  · exact takeFact g₃ (by decide)
  · exact takeFact g₄ (by decide)
  · exact takeFact g₅ (by decide)
  · exact takeFact g₆ (by decide)
  · exact takeFact g₇ (by decide)
  · exact takeFact (splitFact i).1 (by decide)
  · exact takeFact (splitFact a).1 (by decide)
  · exact takeFact (splitFact s).1 (by decide)

private theorem givenFacts (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ u ∈ common, Deduction Γ (read u atFields) (2^256) 12) := by
  have h := paidKept hl Link.keptRank
  have c := paidCond hc
  have mem := (splitFact c).2
  have i := (splitFact h).1
  have t := (splitFact h).2
  have a := (splitFact t).1
  have t := (splitFact t).2
  have s := (splitFact t).1
  have t := (splitFact t).2
  have l := (splitFact (splitFact (splitFact t).2).2).1
  intro u hu
  simp only [common,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact takeFact (splitFact (splitFact l).2).2 (by decide)
  all_goals rw [Line.read_rename,two_map]
  · exact takeFact (splitFact mem).1 (by decide)
  · exact takeFact (splitFact i).2 (by decide)
  · exact takeFact (splitFact a).2 (by decide)
  · exact takeFact (splitFact s).2 (by decide)

private theorem givenFields (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept))) :
    (∀ i, Deduction Γ (guard (field i)) (2^256) 12) ∧
    (∀ u ∈ common, Deduction Γ (read u atFields) (2^256) 12) := by
  exact ⟨givenGuards hc hl, givenFacts hc hl⟩

private theorem withInput (hc : Ref Γ condition) (hl : Ref Γ (laws (attached Link.kept)))
    (hz : Ref Γ (guard (name z))) : Supply Γ atFields common (2^256) 12 := by
  obtain ⟨gs,facts⟩ := givenFields hc hl
  refine ⟨fun j => ?_,facts⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [atFields,Link.args,Fin.snoc_last]
    exact (Deduction.hyp hz).enlarge (Nat.zero_le _) (by decide)
  · rw [atFields,Link.args,Fin.snoc_castSucc]
    exact gs i

theorem atSetup : Supply afterSetup atFields common (2^256) 12 := by
  have g : Ref (Telescope.extend start fields) (guard (name z)) :=
    Calibrate.carryGuard fields _ Link.Accept.valid
  exact withInput (.there (.there .here)) (.there .here) (.there (.there (.there (.there g))))

theorem atReadout : Supply (returned Link.kept) atFields common (2^256) 12 :=
  withInput (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
    (Calibrate.inputGuard _)

end Q5Bounds.Frontend.SetProof
end
