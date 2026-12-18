import Q5Bounds.Q5.Lower.Frontend.CodeTermInitial

/-! # Guarded graph witnesses, zero and successor -/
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

open private Link.oppose from Q5Bounds.Q5.Lower.Frontend.CodeLinkBind
open private Line.CheckChild.byContra from Q5Bounds.Q5.Lower.Frontend.CodeCheckChild
open Link (quantified)
open Link.Accept (push)

def branch (Γ : Assumptions F) (p : Form (.raw :: F)) := p :: under Γ

theorem inBranch (m : Match Γ s w σ d) (p : Form (.raw :: F)) :
    Match (branch Γ p) s.up (Link.Accept.push w) (Translation.raised .raw σ) (d+3) :=
  ignore (((m.lift .raw).weaken _).weaken _) top

theorem liftedGuard (g : G Γ x d) (p : Form (.raw :: F)) :
    G (branch Γ p) (old x) (d+3) := by
  rw [G,old,← Line.Gen.wkGuard]
  exact ((g.lift .raw).weaken _).weaken _

theorem upperGuard (p : Form (.raw :: F)) : G (branch Γ p) top d :=
  Line.CheckChild.assume (.there .here)

private theorem useWitness {a : Form (.raw :: F)} {q : Form F}
    (rp : formulaRank (quantified a) + 32 ≤ budget)
    (rq : formulaRank q + 32 ≤ budget)
    (h : Deduction Γ (quantified a) budget d)
    (body : Deduction (branch Γ a) (q.weakenFree Kind.raw) budget e) :
    Deduction Γ q budget (max d e + 24) := by
  let Δ := q.neg :: Γ
  let Θ := branch Δ a
  simp only [quantified,formulaRank_all,formulaRank] at rp
  have w : Deduction Θ (q.weakenFree Kind.raw) budget (e+7) := by
    have j := ((body.intro.intro.weaken (q.neg.weakenFree Kind.raw)).weaken (guard top)).weaken a
    apply ((j.mp (Deduction.hyp (.there .here))).mp (Deduction.hyp .here)).enlarge
    · simp only [formulaRank_weaken,formulaRank]; omega
    · omega
  have v : Deduction Θ .falsum budget (e+9) := by
    apply (Link.oppose w (.there (.there .here))).enlarge
    · rw [formulaRank_weaken]; omega
    · omega
  have all : Deduction Δ (((guard top).imp (a.imp .falsum)).forallFreeTop Kind.raw)
      budget (e+12) := by
    apply v.intro.intro.allI.enlarge _ le_rfl
    simp only [formulaRank]; omega
  apply (Line.CheckChild.byContra (d:=max d e + 21) (by omega) ?_).enlarge le_rfl le_rfl
  exact ((h.weaken _).mp all).enlarge (max_le le_rfl le_rfl) (by omega)

theorem useEx {p : HF.Formula (n+1)}
    (small : 1024 + 4*depth (ex p) ≤ budget)
    (h : Deduction Γ (Line.read (ex p) w) budget d)
    (body : E (branch Γ (Line.read p (Link.Accept.push w))) (old x) (old y) e) :
    E Γ x y (max d e + 24) := by
  have shape : Line.read (ex p) w = quantified (Line.read p (Link.Accept.push w)) := by
    change (Line.read (.all (.imp p .bot)) w).imp .falsum = _
    rw [Line.Ground.readAll]
    rfl
  have rp := smallRead _ w small
  rw [shape] at h rp
  exact useWitness rp (eqPrice _ _) h (by rw [shiftEq]; exact body)

theorem cut {p q : Form F} (r : formulaRank p + 32 ≤ budget) (t : formulaRank q + 32 ≤ budget)
    (a : Deduction Γ p budget d) (b : Deduction (p::Γ) q budget e) :
    Deduction Γ q budget (max d e + 2) := by
  apply (a.cut b).enlarge
  · simp only [formulaRank]; omega
  · omega

theorem guardPrice (u : Raw F) : formulaRank (guard u) + 32 ≤ budget := by
  rw [rank_guard]
  decide

theorem introAt {p q : Form F} (r : formulaRank p + 32 ≤ budget) (t : formulaRank q + 32 ≤ budget)
    (a : Deduction (p::Γ) q budget d) :
    Deduction Γ (p.imp q) budget (d+1) := by
  apply a.intro.enlarge _ le_rfl
  simp only [formulaRank]; omega

theorem applyImp {p q : Form F} (a : Deduction Γ (p.imp q) budget d)
    (b : Deduction Γ p budget e) :
    Deduction Γ q budget (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) (by omega)

theorem atName (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (graphAt s z a) ≤ budget)
    (e : w z = nu (value σ a)) (g : G Γ (nu (value σ a)) d) :
    Deduction Γ (Line.read (graphAt s z a) w) budget (d + 16*depth (graphAt s z a)+8193) := by
  have t := (ok m z room (by rw [e]; exact g)).write
  have l := m.context.equality.identity g
  have q : E Γ (w z) (nu (value σ a)) (d+2) := by rw [e]; exact l
  exact (applyImp t q).enlarge le_rfl (by omega)
theorem twoMoves {r t : Raw F} (l : Move Γ x r d) (h : Move Γ y t d) :
    ∀ i, Move Γ (two x y i) (two r t i) d := by
  intro i
  exact Fin.cases l (fun _ => h) i

theorem threeMoves {r t a b : Raw F} (l : Move Γ x r d) (h : Move Γ y t d)
    (j : Move Γ a b d) :
    ∀ i, Move Γ (three x y a i) (three r t b i) d := by
  intro i
  exact Fin.cases l (twoMoves h j) i

theorem givenEquality (g : G Γ u d) (b : G Γ v d) :
    Move (nameEquality u v :: Γ) u v (d+1) :=
  ⟨g.weaken _,b.weaken _,Line.CheckChild.assume .here⟩

theorem zeroCompare (h : Extension Γ d) (g : G Γ u d) :
    Compare Γ (empty u) (nameEquality u (nu zero)) budget (d+2048) := by
  have a := emptyDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.zero ≤ budget := by omega
  have l := smallRead S.zero (fun _ => u) b
  have r := eqPrice u (nu zero)
  refine ⟨l,r,(uniqueEmpty h g).enlarge le_rfl (by omega),?_⟩
  have z := givenEquality g (guardedZero h)
  have t := transport (w:=fun _ => u) (r:=fun _ => nu zero)
    S.zero (h.weaken _) (fun _ => z) b
  apply (t.write.mp ((emptyZero h).weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem atZero : At (B:=B) (MatrixEval.Limited.numeral 0) := by
  intro F Γ d n s w σ m z _ g
  rw [valueZero]
  unfold graphAt
  rw [MatrixEval.Limited.numeral,SetArithmetic.graph,Line.read_rename]
  exact (zeroCompare m.context g).raise (by omega)

theorem succCompare (h : Extension Γ d) (g : G Γ u d) (r : Num F) (a : G Γ (nu r) d) :
    Compare Γ (successor (nu r) u) (nameEquality u (nu (succ r))) budget (d+2048) := by
  have l := succDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.succ ≤ budget := by omega
  have ar := smallRead S.succ (two (nu r) u) b
  have br := eqPrice u (nu (succ r))
  refine ⟨ar,br,(uniqueSucc h g r a).enlarge le_rfl (by omega),?_⟩
  have z := givenEquality (g.enlarge le_rfl (Nat.le_add_right _ 1)) (guardedSucc h r a)
  have x := (same h a).weaken (nameEquality u (nu (succ r)))
  have t := transport S.succ ((h.weaken _).raise (Nat.le_add_right _ 2))
    (twoMoves x (z.raise (by omega))) b
  apply (t.write.mp ((stepAt h r).weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega
open SetArithmetic (rename)
open Link.Accept (push)
open Line.CheckChild (project pairI exI assume)

def operands (Γ : Assumptions F) (u v : Raw F) := nameEquality u v :: guard v :: Γ

theorem withOperand {j : Nat} (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (graphAt s z a) ≤ budget) (g : G Γ (w z) d)
    (t : Deduction Γ (Line.read (graphAt s z a) w) budget j)
    (body : Move (operands Γ (w z) (nu (value σ a))) (w z) (nu (value σ a)) (d+2) →
      E (operands Γ (w z) (nu (value σ a))) x y e) :
    E Γ x y (max (max (d+16*depth (graphAt s z a)+8192) j) e + 7) := by
  have p := applyImp (ok m z room g).read t
  have q : G Γ (nu (value σ a)) (d+depth (graphAt s z a)) := m.guards.term s z a
  have l := body ⟨(g.weaken _).weaken _,assume (.there .here),assume .here⟩
  have r := cut (eqPrice _ _) (eqPrice _ _) (p.weaken _) l
  exact (cut (guardPrice _) (eqPrice _ _) q r).enlarge le_rfl (by omega)

theorem succOut {r : Num F} (h : Extension Γ d) (g : G Γ u d) (mv : Move Γ x (nu r) d)
    (t : Deduction Γ (successor x u) budget e) : E Γ u (nu (succ r)) (max d e + 2048) := by
  have l := succDepth
  have lo : 4096 ≤ budget := by decide
  have b : 1024 + 4 * depth S.succ ≤ budget := by omega
  have z := transport S.succ (h.raise (Nat.le_add_right _ 2))
    (twoMoves (mv.raise (by omega)) (same h g)) b
  exact (applyImp (uniqueSucc h g r mv.right) (applyImp z.read t)).enlarge le_rfl (by omega)

abbrev unary (s : Slots B [] n) (z : Fin n) (a : Arg B) :=
  ex (andF (graphAt s.up 0 a) (rename (two 0 z.succ) S.succ))

theorem unaryOut (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (unary s z a) ≤ budget) (g : G Γ (w z) d)
    (t : Deduction Γ (Line.read (unary s z a) w) budget 0) :
    E Γ (w z) (nu (succ (value σ a))) (d+16*depth (unary s z a)+8190) := by
  let p := andF (graphAt s.up 0 a) (rename (two 0 z.succ) S.succ)
  let P := Line.read p (Link.Accept.push w)
  have l : depth (unary s z a) = max (depth (graphAt s.up 0 a)) (depth S.succ + 1)+2+3 := by
    rw [unary,depth_ex,depth_and,depth_rename]
  have r : 34+4*depth p ≤ budget := by change 1024+4*depth (ex p) ≤ budget at room; rw [depth_ex] at room; omega
  obtain ⟨a₁,a₂⟩ := Line.CheckChild.project (p:=graphAt s.up 0 a) (q:=rename (two 0 z.succ) S.succ) (ρ:=Link.Accept.push w) r (show Deduction (branch Γ P) P budget 0 from assume .here)
  rw [Line.read_rename,SetArithmetic.two_map] at a₂
  have u := inBranch m P
  have v := liftedGuard g P
  let τ : Sub B (.raw::F) := Translation.raised Kind.raw σ
  have f : E (branch Γ P) (old (w z)) (nu (succ (value τ a)))
      (max (max (d+3+16*depth (graphAt s.up 0 a)+8192) (0+8)) (max (d+3+2) (0+8+2)+2048) + 7) := by
    apply withOperand ok u 0 (by omega) (upperGuard P) a₁
    intro mv
    exact succOut ((u.context.weaken _).weaken _) ((v.weaken _).weaken _) mv
      ((a₂.weaken _).weaken _)
  unfold τ at f
  rw [shiftValue] at f
  exact (useEx (x:=w z) (y:=nu (succ (value σ a))) room t f).enlarge le_rfl (by omega)

theorem unaryIn (ok : At a) (m : Match Γ s w σ d) (z : Fin n)
    (room : 1024 + 4*depth (unary s z a) ≤ budget) (g : G Γ (w z) d)
    (t : E Γ (w z) (nu (succ (value σ a))) 0) :
    Deduction Γ (Line.read (unary s z a) w) budget (d+16*depth (unary s z a)+8190) := by
  let r := nu (value σ a)
  have l : depth (unary s z a) = max (depth (graphAt s.up 0 a)) (depth S.succ + 1)+2+3 := by
    rw [unary,depth_ex,depth_and,depth_rename]
  have q : G Γ r (d+depth (graphAt s.up 0 a)) := m.guards.term s.up 0 a
  have v : G (guard r :: Γ) r (d+1) := assume .here
  have f := atName ok (ignore (m.weaken (guard r)) r) 0 (by omega) rfl v
  have k := applyImp (succCompare (m.context.weaken (guard r)) (g.weaken _) (value σ a) v).write (t.weaken _)
  have b : Deduction (guard r::Γ) (Line.read (rename (two 0 z.succ) S.succ) (Fin.cases r w))
      budget (max (d+1+2048) (0+1)+1) := by
    rw [Line.read_rename,SetArithmetic.two_map]
    exact k
  have y := pairI (by rw [depth_and,depth_rename]; omega) f b
  have p := exI (by change 34+4*depth (unary s z a) ≤ budget; omega) v y
  exact (cut (guardPrice _) (smallRead _ w room) q p).enlarge le_rfl (by omega)

theorem atSucc (ok : At a) : At (MatrixEval.Limited.succ a) := by
  intro F Γ d n s w σ m z room g
  rw [valueSucc]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.succ,SetArithmetic.graph] at room ⊢
  change 1024+4*depth (unary s z a) ≤ budget at room
  have r := smallRead _ w room
  have t := eqPrice (w z) (nu (succ (value σ a)))
  change Compare _ _ _ _ (d+16*depth (unary s z a)+8192)
  refine ⟨r,t,?_,?_⟩
  · exact (introAt r t (unaryOut ok (m.weaken _) z room (g.weaken _) (assume .here))).enlarge le_rfl (by omega)
  · exact (introAt t r (unaryIn ok (m.weaken _) z room (g.weaken _) (assume .here))).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
