import Q5Bounds.Q5.Lower.Frontend.CodeTermAtoms

/-! # Slotwise transport for finite set formulas on hereditary names -/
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

structure Move (Γ : Assumptions F) (u v : Raw F) (d : Nat) : Prop where
  left : G Γ u d
  right : G Γ v d
  eq : E Γ u v d

theorem same (h : Extension Γ d) (g : G Γ u d) : Move Γ u u (d+2) :=
  ⟨g.enlarge le_rfl (by omega),g.enlarge le_rfl (by omega),h.equality.identity g⟩

theorem Move.raise (a : Move Γ u v d) (r : d ≤ e) : Move Γ u v e :=
  ⟨a.left.enlarge le_rfl r,a.right.enlarge le_rfl r,a.eq.enlarge le_rfl r⟩

theorem Move.flip (a : Move Γ u v d) (h : Extension Γ d) : Move Γ v u (d+5) :=
  ⟨a.right.enlarge le_rfl (by omega),a.left.enlarge le_rfl (by omega),
    ((h.equality.reverse a.left a.right).mp a.eq).enlarge (max_le le_rfl le_rfl) (by omega)⟩

theorem Move.weaken (a : Move Γ u v d) (p : Form F) : Move (p::Γ) u v (d+1) :=
  ⟨a.left.weaken p,a.right.weaken p,a.eq.weaken p⟩

theorem Move.lift (a : Move Γ u v d) (k : Kind) :
    Move (liftHyps k Γ) (u.weakenFree k) (v.weakenFree k) (d+1) := by
  have l := a.left.lift k
  have r := a.right.lift k
  have e := a.eq.lift k
  rw [Line.Gen.wkGuard] at l r
  rw [shiftEq] at e
  exact ⟨l,r,e⟩

theorem equalMove (h : Extension Γ d) (a : Move Γ u v d) (b : Move Γ x y d) :
    Deduction Γ ((nameEquality u x).imp (nameEquality v y)) budget (d+16) := by
  have z := (a.flip h).eq
  have l := h.equality.chain a.right a.left b.left
  have r := h.equality.chain a.right b.left b.right
  have k := ((l.mp z).weaken (nameEquality u x)).mp (.hyp .here)
  apply (((r.weaken _).mp k).mp (b.eq.weaken _)).intro.enlarge
  · have p := eqPrice u x
    have q := eqPrice v y
    simp only [formulaRank]; omega
  · omega

theorem memberMove (h : Extension Γ d) (a : Move Γ u v d) (b : Move Γ x y d) :
    Deduction Γ ((quotientMember u x).imp (quotientMember v y)) budget (d+10) := by
  have t := h.equality.changeMember a.left a.right b.left b.right
  exact ((t.mp a.eq).mp b.eq).enlarge (by simp) (by omega)

def under (Γ : Assumptions F) := guard top :: liftHyps .raw Γ

theorem underExt (h : Extension Γ d) : Extension (under Γ) (d+2) :=
  (h.lift .raw).weaken _

private theorem below {a b : Form (.raw::F)}
    (ra : formulaRank a + 32 ≤ budget) (rb : formulaRank b + 32 ≤ budget)
    (t : Deduction (under Γ) (a.imp b) budget d) :
    Deduction Γ ((Link.Accept.Natural.every a).imp (Link.Accept.Natural.every b))
      budget (d+9) := by
  let p := Link.Accept.Natural.every a
  have src : Deduction (p::Γ) (((guard top).imp a).forallFreeTop Kind.raw) 0 0 := .hyp .here
  have g := ((Local.Owner.opened src).weaken (guard top)).mp (Deduction.hyp .here)
  unfold under at t
  have v := ((t.intro.weaken (p.weakenFree Kind.raw)).weaken (guard top)).mp (Deduction.hyp .here)
  apply ((v.mp g).intro.allI (Γ:=p::Γ) (s:=Kind.raw)).intro.enlarge
  · have lo : 64 ≤ budget := by decide
    simp only [p,Link.Accept.Natural.every,formulaRank,formulaRank_all,rank_guard,
      ← Nat.add_max_add_right,Nat.max_le]; omega
  · omega

theorem transport {r : Fin n → Raw F} (φ : HF.Formula n)
    (h : Extension Γ d) (m : ∀ i, Move Γ (w i) (r i) d)
    (small : 1024 + 4 * depth φ ≤ budget) :
    Compare Γ (Line.read φ w) (Line.read φ r) budget (d + 16*depth φ + 32) := by
  induction φ generalizing F d with
  | bot =>
    have t : Deduction Γ (.imp .falsum .falsum) budget (d+32) := by
      have y : Deduction (.falsum :: Γ) .falsum 0 0 := .hyp .here
      exact y.intro.enlarge (by simp only [formulaRank]; exact (by decide : max 0 (max 0 (0 + 1) + 1) ≤ budget)) (by omega)
    rw [depth]
    exact ⟨smallRead _ _ small,smallRead _ _ small,t,t⟩
  | eq i j =>
    rw [Line.read_ambient,Line.read_ambient]
    refine ⟨eqPrice _ _,eqPrice _ _,?_,?_⟩
    · exact (equalMove h (m i) (m j)).enlarge le_rfl (by omega)
    · exact (equalMove (h.raise (Nat.le_add_right _ 5)) ((m i).flip h) ((m j).flip h)).enlarge
        le_rfl (by omega)
  | mem i j =>
    rw [Line.read_ambient,Line.read_ambient]
    refine ⟨memPrice _ _,memPrice _ _,?_,?_⟩
    · exact (memberMove h (m i) (m j)).enlarge le_rfl (by omega)
    · exact (memberMove (h.raise (Nat.le_add_right _ 5)) ((m i).flip h) ((m j).flip h)).enlarge
        le_rfl (by omega)
  | imp p q ih jh =>
    have a := ih h m (by rw [depth] at small; omega)
    have b := jh h m (by rw [depth] at small; omega)
    let e := d+16*depth (p.imp q)+24
    have f := a.raise (show _ ≤ e by unfold e; rw [depth]; omega)
    have g := b.raise (show _ ≤ e by unfold e; rw [depth]; omega)
    exact (f.arrow g (smallRead _ w small) (smallRead _ r small)).raise (by unfold e; omega)
  | all p ih =>
    have z := (underExt h).raise (Nat.le_add_right _ 2)
    have topGuard : G (under Γ) top (d+2) := Line.CheckChild.assume .here
    have k : ∀ i, Move (under Γ) ((Link.Accept.push w) i) ((Link.Accept.push r) i) (d+4) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact same (underExt h) topGuard
      · exact ((((m j).lift .raw).weaken _).raise (by omega))
    have a := ih z k (by rw [depth] at small; omega)
    refine ⟨smallRead _ _ small,smallRead _ _ small,?_,?_⟩
    · rw [Line.Ground.readAll,Line.Ground.readAll]
      exact (below a.left a.right a.read).enlarge le_rfl (by rw [depth]; omega)
    · rw [Line.Ground.readAll,Line.Ground.readAll]
      exact (below a.right a.left a.write).enlarge le_rfl (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
