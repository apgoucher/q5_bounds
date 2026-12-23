import Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

/-! # Returning from the two raw witnesses of the ground search -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open Line.Ground (numExists)
open GraphKit (depth depth_and depth_ex)
open RawAccessibleNames (guard)
open private Link.Accept.eliminate from Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept
open private ForcedFinish.searchShape from Q5Bounds.Q5.Lower.Frontend.CodeSearchMatrix
open Proof

variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

/-- Insert a denial of the answer beneath the five fields contributed
by the two binders. The local proof itself has no denial as a premise. -/
private theorem refute {a b c e f q : Form F}
    (ha : formulaRank a ≤ 2^255) (hb : formulaRank b ≤ 2^255)
    (hc : formulaRank c ≤ 2^255) (he : formulaRank e ≤ 2^255)
    (hf : formulaRank f ≤ 2^255) (hq : formulaRank q ≤ 28)
    (body : Deduction (a :: b :: c :: e :: f :: Γ) q (2^256) d) :
    Deduction (a :: b :: c :: e :: f :: q.neg :: Γ) .falsum (2^256) (d+20) := by
  let Δ := a :: b :: c :: e :: f :: q.neg :: Γ
  have u : Deduction Δ (f.imp (e.imp (c.imp (b.imp (a.imp q))))) _ _ :=
    ((((((body.intro.intro.intro.intro.intro.weaken q.neg).weaken f).weaken e).weaken c).weaken b).weaken a)
  have s := ((((u.mp (.hyp (.there (.there (.there (.there .here)))))).mp
    (.hyp (.there (.there (.there .here))))).mp (.hyp (.there (.there .here)))).mp
      (.hyp (.there .here))).mp (.hyp .here)
  have v : Deduction Δ q (2^256) (d+16) := by
    apply s.enlarge
    · simp only [formulaRank,Nat.zero_max]; omega
    · simp only [Nat.zero_max]; omega
  obtain ⟨t,r,h⟩ := v
  refine ⟨.contradiction t (.hyp (.there (.there (.there (.there (.there .here)))))),?_,?_⟩
  · simp only [rank_contradiction,Proof.rank,formulaRank]; omega
  · simp only [height_contradiction,Proof.height]; omega

private theorem conclude {p q : Form F} (hp : formulaRank p ≤ 2^255)
    (hq : formulaRank q ≤ 28)
    (body : Deduction (p :: q.neg :: Γ) .falsum (2^256) (d+40)) :
    Deduction (p :: Γ) q (2^256) (d+50) := by
  obtain ⟨t,r,h⟩ := body
  let a : Proof (q.neg :: p :: Γ) .falsum :=
    (((t.intro.intro.weaken p).weaken q.neg).mp (.hyp .here)).mp (.hyp (.there .here))
  refine ⟨.byContradiction a,?_,?_⟩
  · simp only [a,Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank]; omega
  · simp only [a,Proof.byContradiction,Proof.falseE,Proof.height]; omega

private theorem cheap {n : Nat} {p : HF.Formula n} (v : Fin n → Raw F)
    (h : depth p ≤ 2^250) : formulaRank (read p v) ≤ 2^255 :=
  (Line.read_rank _ _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 18).trans
    (by decide))

private theorem numD {n : Nat} (x : Fin n) :
    depth (VonNeumannArithmetic.number x) = 19 := rfl

private theorem refuteBind {a : Form (.raw :: F)} {b c : Form (.raw :: .raw :: F)}
    {q : Form F} (ha : formulaRank a ≤ 2^255) (hb : formulaRank b ≤ 2^255)
    (hc : formulaRank c ≤ 2^255) (hq : formulaRank q ≤ 28)
    (body : Deduction (c :: Link.Accept.bind (Link.Accept.bind Γ a) b)
      ((q.weakenFree Kind.raw).weakenFree Kind.raw) (2^256) d) :
    Deduction (c :: Link.Accept.bind (Link.Accept.bind (q.neg :: Γ) a) b)
      .falsum (2^256) (d+20) := by
  apply refute _ _ _ _ _ _ body
  · exact hc
  · exact hb
  · rw [rank_guard]; decide
  · rw [formulaRank_weaken]; exact ha
  · rw [formulaRank_weaken,rank_guard]; decide
  · rw [formulaRank_weaken,formulaRank_weaken]; exact hq

private theorem unroll (p : HF.Formula 1) (m : HF.Formula 3)
    (eq : p = numExists (numExists m)) (small : depth p ≤ 2^250)
    (i : Variable F Kind.num) (w : Fin 1 → Raw F)
    (h : Deduction (Link.Accept.two Γ w m) (ReturnCheck.guarded (.there (.there i))) (2^256) d) :
    Deduction (read p w :: Γ) (ReturnCheck.guarded i) (2^256) (d+50) := by
  subst p
  have r := cheap w small
  have s := ReturnCheck.guarded_rank i
  have cap : depth m ≤ 2^250 := by
    simp only [numExists,depth_ex,depth_and,numD] at small
    omega
  apply conclude r s
  apply Link.Accept.eliminate w m (r.trans (by decide))
  rw [← liftGuarded,← liftGuarded] at h
  refine refuteBind ?_ ?_ (cheap _ cap) s h
  · exact cheap _ (by rw [numD]; decide)
  · exact cheap _ (by rw [numD]; decide)

def input : Fin 1 → Raw Env := fun _ => name z
def opened := Link.Accept.two (returned Link.kept) input matrix
def request : Variable (.raw :: .raw :: Env) Kind.num := .there (.there z)

theorem discharge (h : Deduction opened (ReturnCheck.guarded request) (2^256) d) :
    Deduction (read (Line.searchF MatrixEval.check) input :: returned Link.kept)
      (ReturnCheck.guarded z) (2^256) (d+50) :=
  unroll _ matrix ForcedFinish.searchShape Line.check_depth z input h

end Q5Bounds.Frontend.SetProof.Positive
end
