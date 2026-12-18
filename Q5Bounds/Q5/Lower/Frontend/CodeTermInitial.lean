import Q5Bounds.Q5.Lower.Frontend.CodeTermTransport

/-! # Closed successor law and extensional uniqueness of the first two graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open Link (both)
open Link.Accept.Natural (every contains)

def stepLaw (F : Ctx) : Form F :=
  (successor (name (F:=.num::F) .here) (nu (succ (number .here)))).forallFreeTop Kind.num

private theorem mapStep {J : Ctx} (τ : Actual (.num::F) J) :
    inst (successor (name .here) (nu (succ (number .here)))) τ =
      successor (nu (τ .here)) (nu (succ (τ .here))) := by
  unfold successor
  rw [Line.read_ambient,Line.read_ambient,Local.substAmbient]
  apply congrArg (GraphKit.ambient _)
  exact SetArithmetic.two_map (fun x : Raw (.num :: F) =>
    x.substituteMapped VariableSubstitution.boundId τ) _ _

theorem step (h : Extension Γ d) : Deduction Γ (stepLaw F) budget d := by
  induction h with
  | initial =>
    have z := Link.Accept.successorNumeral .here (Numeric.shift .num Link.Accept.law) (by decide +kernel)
    apply z.allI.enlarge _ (by decide)
    have a := Line.read_rank S.succ (two (name (F:=.num::base) .here) (nu (succ (number .here))))
    have b : depth S.succ ≤ 64 := by decide +kernel
    have c : 8192 ≤ budget := by decide
    change max 8192 (formulaRank (Line.read S.succ (two (name (F:=.num::base) .here) (nu (succ (number .here)))))+2) ≤ budget
    omega
  | lift _ i ih =>
    have u := ih.lift i
    rw [Line.Gen.wk,stepLaw,Reflection.substAll,mapStep] at u
    exact u
  | weaken _ p ih => exact ih.weaken p
  | raise _ r ih => exact ih.enlarge le_rfl r

theorem succDepth : depth S.succ ≤ 64 := by decide +kernel
theorem emptyDepth : depth S.zero ≤ 64 := by decide +kernel

theorem stepAt (h : Extension Γ d) (r : Num F) :
    Deduction Γ (successor (nu r) (nu (succ r))) budget (d+1) := by
  have t := step h
  unfold stepLaw at t
  have q := t.allE r
  rw [← show inst (successor (name (F:=.num::F) .here) (nu (succ (number .here))))
      (VariableSubstitution.instantiateFreeTop r) = successor (nu r) (nu (succ r)) from
    mapStep (VariableSubstitution.instantiateFreeTop r)]
  apply q.enlarge _ le_rfl
  have a := Line.read_rank S.succ (two (name (F:=.num::F) .here) (nu (succ (number .here))))
  have b := succDepth
  have c : 1024 ≤ budget := by decide
  unfold successor
  omega

theorem guardedSucc (h : Extension Γ d) (r : Num F) (g : G Γ (nu r) d) :
    G Γ (nu (succ r)) (d+1) := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  exact ((Guards.successor law r).mp g).enlarge (max_le le_rfl (by decide)) (by omega)

private theorem unique (h : Extension Γ d) (a : G Γ u d) (b : G Γ v d)
    (δ : Option (Form (.raw :: F)))
    (ru : formulaRank (Link.Accept.Natural.test δ (contains u)) ≤ 200)
    (rv : formulaRank (Link.Accept.Natural.test δ (contains v)) ≤ 200)
    (j : Deduction Γ (every (Link.Accept.Natural.test δ (contains v))) budget d) :
    Deduction Γ ((every (Link.Accept.Natural.test δ (contains u))).imp (nameEquality u v)) budget (d+30) := by
  let p := every (Link.Accept.Natural.test δ (contains u))
  let q := every (Link.Accept.Natural.test δ (contains v))
  have f : Deduction (p::q::Γ) p 32768 0 := Line.CheckChild.assume .here
  have g : Deduction (p::q::Γ) q 32768 0 := Line.CheckChild.assume (.there .here)
  have t := (Link.Accept.Natural.matching δ ru rv f g).intro.intro
  have k : Deduction Γ (q.imp (p.imp (Link.Accept.Natural.same u v))) budget 25 := by
    apply t.enlarge _ le_rfl
    have l : 32768 ≤ budget := by decide
    have m := qrank (top : Raw (.raw::F)) (old u)
    have n := qrank (top : Raw (.raw::F)) (old v)
    simp only [p,q,every,Link.Accept.Natural.same,Link.Accept.Natural.iffAt,contains,
      both,formulaRank,rank_guard,formulaRank_all] at *
    omega
  have l := h.length
  apply (((h.equality.extensional a b).weaken p).mp (((k.mp j).weaken p).mp (.hyp .here))).intro.enlarge
  · have m := eqPrice u v
    have lo : 1024 ≤ budget := by decide
    simp only [p,every,formulaRank,rank_guard,formulaRank_all]; omega
  · omega

theorem uniqueEmpty (h : Extension Γ d) (g : G Γ u d) :
    Deduction Γ ((empty u).imp (nameEquality u (nu zero))) budget (d+30) := by
  have z := emptyZero h
  unfold empty at z ⊢
  rw [Line.read_ambient] at z ⊢
  apply unique h g (guardedZero h) none _ _ z
  all_goals simp only [Link.Accept.Natural.test,formulaRank,contains]; have a := qrank (top : Raw (.raw::F)) (old u)
  all_goals have := qrank (top : Raw (.raw::F)) (old (nu zero)); omega

def choice (x : Raw F) : Form (.raw::F) :=
  ((contains x).imp .falsum).imp (nameEquality top (old x))

private theorem choicePrice (x y : Raw F) :
    formulaRank (Link.Accept.Natural.test (some (choice x)) (contains y)) ≤ 200 := by
  have a := erank (top : Raw (.raw::F)) (old x)
  have b := qrank (top : Raw (.raw::F)) (old x)
  have c := qrank (top : Raw (.raw::F)) (old y)
  simp only [Link.Accept.Natural.test,choice,contains,Link.Accept.Natural.iffAt,both,formulaRank]
  omega

theorem uniqueSucc (h : Extension Γ d) (g : G Γ u d) (r : Num F) (a : G Γ (nu r) d) :
    Deduction Γ ((successor (nu r) u).imp (nameEquality u (nu (succ r)))) budget (d+31) := by
  have z := stepAt h r
  unfold successor at z ⊢
  rw [Line.read_ambient] at z ⊢
  exact unique (h.raise (Nat.le_add_right _ 1)) (g.enlarge le_rfl (by omega)) (guardedSucc h r a)
    (some (choice (nu r))) (choicePrice _ _) (choicePrice _ _) z

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
