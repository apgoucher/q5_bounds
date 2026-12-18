import Q5Bounds.Q5.Lower.Frontend.CodeTermClosed

/-! # Three set principles for addition at guarded names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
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
open RawEventualStage (numeralLaw)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {k : Nat} {x y u v : Raw F}

open private Equality.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
open SetArithmetic (rename)
open Line.CheckChild (applyAll)

abbrev cap : Nat := 2^240
abbrev D (Γ : Assumptions F) (p : Form F) (d : Nat) := Deduction Γ p cap d
abbrev Good (Γ : Assumptions F) (u : Raw F) (d : Nat) := D Γ (guard u) d
abbrev sum (r t c : Num F) := graph3 .add r t (nu c)

abbrev seedF : HF.Formula 0 :=
  .all (.all (.imp (rename (fun _ => 1) S.domain)
    (.imp (rename (fun _ => 0) S.zero) (rename (three 1 0 1) S.add))))

abbrev advanceF : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.imp (rename (three 4 3 2) S.add)
    (.imp (rename (two 3 1) S.succ)
      (.imp (rename (two 2 0) S.succ) (rename (three 4 1 0) S.add))))))))

abbrev uniqueF : HF.Formula 0 :=
  .all (.all (.all (.all (.imp (rename (three 3 2 1) S.add)
    (.imp (rename (three 3 2 0) S.add) (.eq 1 0))))))

abbrev Fact (Γ : Assumptions F) (p : HF.Formula 0) (d : Nat) :=
  D Γ (Line.read p Fin.elim0) d

structure Laws : Prop where
  seed : Fact start seedF cap
  advance : Fact start advanceF cap
  unique : Fact start uniqueF cap

theorem liftFact {p : HF.Formula 0} (a : Fact Γ p d) :
    Fact (liftHyps .num Γ) p (d+1) := Equality.liftClosed .num a

theorem getSeed (law : Fact Γ seedF d) (r : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu zero) d)
    (nr : D Γ (Positive.natural (nu r)) d) (zz : D Γ (empty (nu zero)) d) :
    D Γ (sum r zero r) (d+6) := by
  have h := applyAll (by decide +kernel) law a
  have q := applyAll (by decide +kernel) h b
  let w : Fin 2 → Raw F := Fin.cases (nu zero) (Fin.cases (nu r) Fin.elim0)
  change D Γ ((Line.read (rename (fun _ => 1) S.domain) w).imp
    ((Line.read (rename (fun _ => 0) S.zero) w).imp
      (Line.read (rename (three 1 0 1) S.add) w))) _ at q
  rw [Line.read_rename,Line.read_rename,Line.read_rename,SetArithmetic.three_map] at q
  exact ((q.mp nr).mp zz).enlarge (by simp) (by omega)

theorem getAdvance (law : Fact Γ advanceF d) (r t c : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu t) d) (g : Good Γ (nu c) d)
    (b' : Good Γ (nu (succ t)) d) (g' : Good Γ (nu (succ c)) d)
    (bt : D Γ (successor (nu t) (nu (succ t))) d)
    (gc : D Γ (successor (nu c) (nu (succ c))) d)
    (p : D Γ (sum r t c) d) :
    D Γ (sum r (succ t) (succ c)) (d+13) := by
  have h := applyAll (by decide +kernel) law a
  have i := applyAll (by decide +kernel) h b
  have j := applyAll (by decide +kernel) i g
  have l := applyAll (by decide +kernel) j b'
  have q := applyAll (by decide +kernel) l g'
  let w : Fin 5 → Raw F := Fin.cases (nu (succ c)) (Fin.cases (nu (succ t)) (Fin.cases
    (nu c) (Fin.cases (nu t) (Fin.cases (nu r) Fin.elim0))))
  change D Γ ((Line.read (rename (three 4 3 2) S.add) w).imp
    ((Line.read (rename (two 3 1) S.succ) w).imp
      ((Line.read (rename (two 2 0) S.succ) w).imp
        (Line.read (rename (three 4 1 0) S.add) w)))) _ at q
  simp only [Line.read_rename,SetArithmetic.three_map,SetArithmetic.two_map] at q
  exact (((q.mp p).mp bt).mp gc).enlarge (by simp) (by omega)

theorem getUnique (law : Fact Γ uniqueF d) (r t c z : Num F)
    (a : Good Γ (nu r) d) (b : Good Γ (nu t) d)
    (g : Good Γ (nu c) d) (g' : Good Γ (nu z) d)
    (p : D Γ (sum r t c) d) (u : D Γ (sum r t z) d) :
    D Γ (nameEquality (nu c) (nu z)) (d+10) := by
  have h := applyAll (by decide +kernel) law a
  have i := applyAll (by decide +kernel) h b
  have j := applyAll (by decide +kernel) i g
  have q := applyAll (by decide +kernel) j g'
  let w : Fin 4 → Raw F := Fin.cases (nu z) (Fin.cases (nu c) (Fin.cases
    (nu t) (Fin.cases (nu r) Fin.elim0)))
  change D Γ ((Line.read (rename (three 3 2 1) S.add) w).imp
    ((Line.read (rename (three 3 2 0) S.add) w).imp
      (Line.read (.eq 1 0) w))) _ at q
  simp only [Line.read_rename,SetArithmetic.three_map] at q
  rw [Line.read_ambient (.eq ..)] at q
  exact ((q.mp p).mp u).enlarge (by simp) (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
