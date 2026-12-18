import Q5Bounds.Q5.Lower.Frontend.CodeGroundUniversal

/-! # Arithmetic term conversion at every output coordinate -/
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

abbrev graphAt (s : Slots B [] n) (z : Fin n) (t : Arg B) := SetArithmetic.graph S s z t

def At (t : Arg B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F}, Match Γ s w σ d → ∀ z : Fin n,
    1024 + 4 * depth (graphAt s z t) ≤ budget →
    Deduction Γ (guard (w z)) budget d →
    Compare Γ (Line.read (graphAt s z t) w) (nameEquality (w z) (nu (value σ t)))
      budget (d + 16 * depth (graphAt s z t) + 8192)

theorem ignore (m : Match Γ s w σ d) (x : Raw F) :
    Match Γ s.up (Fin.cases x w) σ d :=
  ⟨m.context,m.hereditary,m.numerical,m.equal⟩

theorem At.term (t : At a) : TermAgreement a := by
  intro F Γ d n s w σ u m small g
  exact t (ignore m u) 0 small g

abbrev G (Γ : Assumptions F) (x : Raw F) (d : Nat) := Deduction Γ (guard x) budget d
abbrev E (Γ : Assumptions F) (x y : Raw F) (d : Nat) := Deduction Γ (nameEquality x y) budget d

theorem eqPrice (u v : Raw F) : formulaRank (nameEquality u v) + 32 ≤ budget :=
  (Nat.add_le_add_right (erank u v) _).trans (by decide)

theorem memPrice (u v : Raw F) : formulaRank (quotientMember u v) + 32 ≤ budget :=
  (Nat.add_le_add_right (qrank u v) _).trans (by decide)

theorem smallRead (φ : HF.Formula n) (w : Fin n → Raw F) (h : 1024 + 4 * depth φ ≤ budget) :
    formulaRank (Line.read φ w) + 32 ≤ budget := by
  have r := Line.read_rank φ w
  omega

theorem var (i : Variable B N) : At (.bvar i) := by
  intro F Γ d n s w σ m z _ g
  unfold graphAt
  rw [SetArithmetic.graph,Line.read_ambient,valueVar]
  change Compare Γ (nameEquality (w z) (w (s.bound i))) (nameEquality (w z) (nu (atVar σ i)))
    budget _
  have h := m.context.equality
  have e := m.equal i
  have l := h.chain g (m.hereditary i) (m.numerical i)
  have r := h.chain g (m.numerical i) (m.hereditary i)
  have q := (h.reverse (m.hereditary i) (m.numerical i)).mp e
  have flip {p q t : Form F} {h : Nat}
      (a : Deduction Γ (p.imp (q.imp t)) budget (d+6)) (b : Deduction Γ q budget h)
      (rp : formulaRank p + 32 ≤ budget) (rt : formulaRank t + 32 ≤ budget) (small : h ≤ d+5) :
      Deduction Γ (p.imp t) budget (d+10) := by
    apply (((a.weaken p).mp (.hyp .here)).mp (b.weaken p)).intro.enlarge
    · simp only [formulaRank]; omega
    · omega
  refine ⟨eqPrice _ _,eqPrice _ _,?_,?_⟩
  · exact (flip l e (eqPrice _ _) (eqPrice _ _) (by omega)).enlarge le_rfl (by omega)
  · exact (flip r (q.enlarge (max_le le_rfl le_rfl) le_rfl) (eqPrice _ _) (eqPrice _ _) (by omega)).enlarge
      le_rfl (by omega)

theorem shiftRead (k : Kind) (p : HF.Formula n) (w : Fin n → Raw F) :
    (Line.read p w).weakenFree k = Line.read p (fun i => (w i).weakenFree k) := by
  rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient]

theorem shiftEq (k : Kind) (u v : Raw F) :
    (nameEquality u v).weakenFree k = nameEquality (u.weakenFree k) (v.weakenFree k) := by
  rw [Line.Gen.wk,subst_nameEquality]
  exact congrArg₂ nameEquality (Line.Gen.wkTerm k u) (Line.Gen.wkTerm k v)

theorem shiftValue (k : Kind) (σ : Sub B F) (t : Arg B) :
    value (Translation.raised k σ) t = (value σ t).weakenFree k := by
  have h := numericLift k σ (.equal t t)
  change Formula.equal ((value σ t).weakenFree k) ((value σ t).weakenFree k) =
    Formula.equal (value (Translation.raised k σ) t) (value (Translation.raised k σ) t) at h
  have inj (x y : Num (k::F)) (e : Formula.equal x x = Formula.equal y y) : x = y := by
    cases e; rfl
  exact (inj _ _ h).symm

theorem guardedZero (h : Extension Γ d) : G Γ (nu zero) d := by
  obtain ⟨law⟩ := h.law
  have l := h.length
  exact (zeroGuard law).enlarge (by decide) (by omega)

abbrev empty (x : Raw F) := Line.read S.zero (fun _ => x)
abbrev successor (x y : Raw F) := Line.read S.succ (two x y)

theorem emptyZero (h : Extension Γ d) : Deduction Γ (empty (nu zero)) budget d := by
  induction h with
  | initial =>
    exact (Link.Accept.emptyNumeral Link.Accept.law (by decide +kernel)).enlarge (by decide) (by decide)
  | lift _ k ih =>
    have t := ih.lift k
    unfold empty at t
    rw [shiftRead] at t
    exact t
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
