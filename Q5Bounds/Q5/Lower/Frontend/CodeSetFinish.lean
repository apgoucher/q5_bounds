import Q5Bounds.Q5.Lower.Frontend.CodeSetPacket

/-! # Three set deductions over the same finite background

The rank cap and height cap apply to each derivation independently.
The construction has a single free input. The other two proofs
receive eleven more parameters from that very construction.
-/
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
open Source.Forcing.Realize.Critical
open Q5Bounds.Theory
open private field_eq last_eq from Q5Bounds.Q5.Lower.Frontend.CodeSetPacket

variable {Ω : List (HF.Formula 1)}

/-- These are proof objects in the costed frontend. Their semantic
counterparts are Link.construction_holds, Link.progress and Link.output. -/
structure Three (Ω : List (HF.Formula 1)) : Prop where
  setup : Deriv Ω Link.construction (2^256) (2^254)
  progress : Deriv (common ++ raised Ω) progressF (2^256) (2^254)
  output : Deriv (returning ++ raised Ω) outputF (2^256) (2^254)

/-- The remaining conversions take place at the boundary between the
raw number sort and its set-theoretic copy. -/
structure Calibration : Prop where
  transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384
  reject : Deduction Link.Accept.branch Link.Accept.certificate (2^254) (2^254-4)
  positive : Deduction
    (read (Line.searchF MatrixEval.check) (fun _ => name z) :: returned Link.kept)
    (ReturnCheck.guarded z) (2^256) (2^256-2)

theorem Three.stepAt (p : Three Ω) (b : Background Ω) :
    Deduction afterSetup (ForcedFinish.step Line.acceptable) (2^256) (2^256+19) := by
  have h := p.progress.transport le_rfl (atProgress b)
  rw [progressF,Line.read_rename,field_eq] at h
  exact h.enlarge le_rfl (by decide)

theorem Three.answerAt (p : Three Ω) (b : Background Ω) (a : Calibration) :
    Deduction (returned Link.kept) (ReturnCheck.guarded z) (2^256) (2^256) := by
  have h := p.output.transport le_rfl (atOutput b a.transfer)
  rw [outputF,last_eq] at h
  have rank := Line.read_rank (Line.searchF MatrixEval.check)
    (fun _ => name z)
  have cap := rank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 Line.check_depth) 18)
  have low := ReturnCheck.guarded_rank z
  apply (h.cut a.positive).enlarge _ (by decide)
  rw [formulaRank]
  omega

theorem Three.compile (p : Three Ω) (b : Background Ω) (a : Calibration) :
    Deduction context conclusion (2^256+101) (2^256+101) :=
  fromProgressGuarded Link.kept Link.keptRank
    (p.setup.atInput (h := 2^254) le_rfl (by decide) b a.transfer a.reject)
    (p.stepAt b) (p.answerAt b a)

end Q5Bounds.Frontend.SetProof
end
