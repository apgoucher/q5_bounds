import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase

/-! # Using a rejection certificate at the two fresh raw witnesses

The arithmetic interpretation must supply a numerical limit. Its other
two arguments are both the original input, as required by the exclusion
in the initial verifier context. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private CodeChecks.rank_absent CodeChecks.test from Q5Bounds.Q5.Lower.Frontend.CodeChecks

abbrev params : Ctx := [.raw,.raw,.num,.num]
abbrev scope := params ++ Uniform.inputScope
def σ : Actual Uniform.inputScope scope :=
  VariableSubstitution.of_renaming (GraphKit.after params)

def certificate : Form scope := .existsE .num (CodeChecks.searchIn MatrixEval.reject σ)

private theorem liftShape (p : MatrixEval.P) :
    Telescope.lift (CodeChecks.absent p) params =
    (Formula.existsE (σ:=language) Kind.num (CodeChecks.searchIn p σ)).neg := by
  rw [Answer.afterLift]
  change ((Formula.existsE (σ:=language) Kind.num (CodeChecks.test p)).neg.substituteFree σ) = _
  simp only [Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped,VariableSubstitution.liftBound_boundId,CodeChecks.searchIn]

theorem absent : Nonempty (Ref branch certificate.neg) := by
  let p := CodeChecks.absent MatrixEval.reject
  let ref : Ref CodeChecks.opened p :=
    .there (.there (.there (.there (.there (.there (.there .here))))))
  let q : Ref start (Telescope.lift p [.num,.num]) :=
    .there (Numeric.shift .num (Numeric.shift .num ref))
  have a : Ref (step start v) (Telescope.lift p [.raw,.num,.num]) :=
    .there (.there (Numeric.shift .raw q))
  have b : Ref branch (Telescope.lift p params) :=
    .there (.there (.there (Numeric.shift .raw a)))
  rw [show Telescope.lift p params = certificate.neg from liftShape _] at b
  exact ⟨b⟩

private theorem price : formulaRank certificate.neg ≤ 43 := by
  rw [← show Telescope.lift (CodeChecks.absent MatrixEval.reject) params = certificate.neg
    from liftShape _,Telescope.rank_lift]
  exact (CodeChecks.rank_absent _).trans (Nat.add_le_add_right MatrixEval.reject_depth.le 1)

private theorem oppose {F : Ctx} {Γ : Assumptions F} {p : Form F}
    (small : formulaRank p.neg ≤ 43) (h : Ref Γ p.neg)
    (u : Deduction Γ p (2^254) (2^254-4)) :
    Deduction Γ .falsum (2^254) (2^254) := by
  obtain ⟨t,r,d⟩ := u
  refine ⟨.contradiction t (.hyp h),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank] at small ⊢
    omega
  · simp only [Proof.height_contradiction,Proof.height]
    omega

theorem viaCertificate
    (step : Deduction inductionScope belongs 65536 65536)
    (bad : Deduction branch certificate (2^254) (2^254-4)) :
    Deduction start (Line.read Line.acceptable v) (2^254) (2^254+30) :=
  absent.elim fun h => acceptable (numberAtInput step) (oppose price h bad)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
