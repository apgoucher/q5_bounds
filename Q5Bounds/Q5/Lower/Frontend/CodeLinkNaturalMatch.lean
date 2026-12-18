import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalTransfer

/-! # Empty sets and successors have uniquely determined members -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
namespace Natural
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

variable {p q w : Form F}

private theorem join (hp : formulaRank p ≤ 200) (hq : formulaRank q ≤ 200)
    (u : Deduction Γ p 32768 d) (v : Deduction Γ q 32768 d) :
    Deduction Γ (both p q) 32768 (d+5) := by
  have h : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply (((h.mp (u.weaken _)).mp (v.weaken _)).intro).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem chain (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (u : Deduction Γ (p.imp w) 32768 d) (v : Deduction Γ (w.imp q) 32768 d) :
    Deduction Γ (p.imp q) 32768 (d+4) := by
  apply ((v.weaken _ |>.mp ((u.weaken _).mp (.hyp .here))).intro).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem vacuous (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (u : Deduction Γ (p.imp .falsum) 32768 d) :
    Deduction Γ (p.imp q) 32768 (d+4) := by
  obtain ⟨x,r,h⟩ := u
  refine ⟨.intro (Proof.falseE ((x.weaken p).mp (.hyp .here))),?_,?_⟩
  · simp only [Proof.falseE,Proof.rank,formulaRank]; omega
  · simp only [Proof.falseE,Proof.height]; omega

def test : Option (Form F) → Form F → Form F
  | none, a => a.imp .falsum
  | some b, a => iffAt a b

private theorem sameTest {δ : Option (Form F)}
    (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100)
    (rp : formulaRank (test δ p) ≤ 200) (rq : formulaRank (test δ q) ≤ 200)
    (x : Deduction Γ (test δ p) 32768 d) (y : Deduction Γ (test δ q) 32768 d) :
    Deduction Γ (iffAt p q) 32768 (d+17) := by
  apply join (d:=d+12) (by rw [formulaRank]; omega) (by rw [formulaRank]; omega)
  · cases δ with
    | none => exact (vacuous hp hq x).enlarge le_rfl (by omega)
    | some b =>
      exact chain hp hq
        (Convert.get (p:=p.imp b) (q:=b.imp p) (by exact (Nat.add_le_add_right rp _).trans (by decide)) x).1
        (Convert.get (p:=q.imp b) (q:=b.imp q) (by exact (Nat.add_le_add_right rq _).trans (by decide)) y).2
  · cases δ with
    | none => exact (vacuous hq hp y).enlarge le_rfl (by omega)
    | some b =>
      exact chain hq hp
        (Convert.get (p:=q.imp b) (q:=b.imp q) (by exact (Nat.add_le_add_right rq _).trans (by decide)) y).1
        (Convert.get (p:=p.imp b) (q:=b.imp p) (by exact (Nat.add_le_add_right rp _).trans (by decide)) x).2

private theorem here {a : Form (.raw :: F)} (r : formulaRank a ≤ 200)
    (u : Deduction Γ (every a) 32768 d) :
    Deduction (guard top :: liftHyps .raw Γ) a 32768 (d+4) := by
  obtain ⟨x,h,s⟩ := u
  let b := (guard top).imp a
  have e : Deduction (liftHyps .raw Γ) b 32768 (d+2) := by
    refine ⟨Proof.allEHere (p:=b) (x.lift .raw),?_,?_⟩
    · erw [Proof.rank_allEHere,Proof.rank_lift]
      simp only [b,formulaRank,rank_guard]; omega
    · erw [Proof.height_allEHere,Proof.height_lift]; omega
  exact ((e.weaken _).mp (.hyp .here)).enlarge (by decide) (by omega)

theorem matching {x y : Raw F} (δ : Option (Form (.raw :: F)))
    (rx : formulaRank (test δ (contains x)) ≤ 200)
    (ry : formulaRank (test δ (contains y)) ≤ 200)
    (u : Deduction Γ (every (test δ (contains x))) 32768 d)
    (v : Deduction Γ (every (test δ (contains y))) 32768 d) :
    Deduction Γ (same x y) 32768 (d+23) := by
  have p : formulaRank (contains x) ≤ 100 := (memPrice ..).trans (by decide)
  have q : formulaRank (contains y) ≤ 100 := (memPrice ..).trans (by decide)
  have w := sameTest p q rx ry (here rx u) (here ry v)
  apply w.intro.allI.enlarge
  · simp only [formulaRank,rank_guard,iffAt,both]; omega
  · omega

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
