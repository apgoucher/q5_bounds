import Q5Bounds.Q5.Lower.Frontend.CodeForceClose

/-! # Opening a rank certificate in the actual verifier context -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Q5Bounds.Choice.SetForcing
open Line (read)
open Line.Ground (atNames Live onNames rotate inductionF progressiveF invariantF)
open SetArithmetic (two)
open private condRank from Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish

variable {k d : Nat} {F : Ctx} {Γ : Assumptions F}

private def named (N i : Raw F) : Form F :=
  (guard i).conj (read (.mem 0 1) (two i N))

def fixed : Fin 9 → Raw Env := fun j => field ⟨j.val,by omega⟩

/-- The three arguments used at specialisation, the single instance
of set induction, and the links between the names and the input. -/
def certificate (B : HF.Formula 1) (links : Form Env) : Form Env :=
  (named (field 3) (field 8)).conj <| (named (field 3) (field 9)).conj <|
    (named (field 3) (field 10)).conj <|
      (atNames (inductionF (invariantF B)) fixed).conj links

def step (B : HF.Formula 1) := atNames (progressiveF (invariantF B)) fixed

private structure Fact (Γ : Assumptions F) (p : Form F) (k d : Nat) : Prop where
  proof : Deduction Γ p k d
  rank : formulaRank p + 2 ≤ k

private theorem Fact.parts {p q : Form F} (a : Fact Γ (p.conj q) k d) :
    Fact Γ p k (d+1) ∧ Fact Γ q k (d+1) := by
  have h := a.rank
  rw [formulaRank] at h
  exact ⟨⟨a.proof.left.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩,
    ⟨a.proof.right.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩⟩

private theorem usable {N i : Raw F} {e : Nat} (a : Fact Γ (named N i) k d)
    (lo : d+1 ≤ e) : Live Γ N i k e :=
  ⟨a.parts.1.proof.enlarge le_rfl lo,a.parts.2.proof.enlarge le_rfl lo⟩

private theorem align :
    (Line.Ground.insert (Line.Ground.insert (Line.Ground.insert fixed (field 8))
      (field 9)) (field 10) ∘ onNames rotate) = η := by
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

theorem verify (B : HF.Formula 1) (links : Form Env)
    (cap : 520 ≤ k) (room : Line.Ground.allCost B ≤ k)
    (rank : formulaRank (certificate B links) + 2 ≤ k)
    (check : Deduction (localΓ B (certificate B links)) (step B) k (k+d)) :
    Deduction (localΓ B (certificate B links)) (sound B) k (k+d+14) := by
  have facts : Fact (localΓ B (certificate B links)) (certificate B links) k 0 :=
    ⟨(Deduction.hyp (.there .here)).enlarge (Nat.zero_le _) le_rfl,rank⟩
  obtain ⟨i,t⟩ := facts.parts
  obtain ⟨a,t⟩ := t.parts
  obtain ⟨s,t⟩ := t.parts
  have rule := t.parts.1.proof.enlarge le_rfl (show 4 ≤ k+d by omega)
  have c : Fact (localΓ B (certificate B links)) condition k 0 :=
    ⟨(Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) le_rfl,
      (Nat.add_le_add_right condRank 2).trans (by omega)⟩
  obtain ⟨g,u⟩ := c.parts
  obtain ⟨m,e⟩ := u.parts
  have hit := Line.Ground.closeAt B fixed room rule check
    (g.proof.enlarge le_rfl (by omega)) (m.proof.enlarge le_rfl (by omega))
    (e.proof.enlarge le_rfl (by omega))
    (usable i (by omega)) (usable a (by omega)) (usable s (by omega))
  rw [align] at hit
  exact hit

/-- Eliminate a readout implication stored with the names. The newly
available root truth and the readout refer to the same condition. -/
theorem readLink (B : HF.Formula 1) (ψ : HF.Formula 8) (links : Form Env)
    (cap : 520 ≤ k)
    (rank : formulaRank (certificate B
      ((atNames (.imp Line.Ground.response ψ) η).conj links)) + 2 ≤ k) :
    Deduction (given B (certificate B ((atNames (.imp Line.Ground.response ψ) η).conj links)))
      (atNames ψ η) k 10 := by
  let info := certificate B ((atNames (.imp Line.Ground.response ψ) η).conj links)
  have facts : Fact (given B info) info k 0 :=
    ⟨(Deduction.hyp (.there (.there .here))).enlarge (Nat.zero_le _) le_rfl,rank⟩
  have link := facts.parts.2.parts.2.parts.2.parts.2.parts.1
  have c : Fact (given B info) condition k 0 :=
    ⟨(Deduction.hyp (.there (.there (.there .here)))).enlarge (Nat.zero_le _) le_rfl,
      (Nat.add_le_add_right condRank 2).trans (by omega)⟩
  obtain ⟨g,u⟩ := c.parts
  obtain ⟨m,e⟩ := u.parts
  have hit := Line.Ground.forceMPAt Line.Ground.response ψ η link.proof
    ((Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _))
    (g.proof.enlarge le_rfl (by decide)) (m.proof.enlarge le_rfl (by decide))
    (e.proof.enlarge le_rfl (by decide))
  exact hit.enlarge (max_le le_rfl (le_trans (Nat.le_succ _) link.rank)) le_rfl

private theorem named_rank (N a : Raw F) : formulaRank (named N a) ≤ 18 :=
  max_le (show 11 ≤ 18 by decide) (Line.read_rank (.mem 0 1) (two a N))

theorem certificate_rank {B : HF.Formula 1} {links : Form Env}
    (cap : 520 ≤ k) (room : Line.Ground.allCost B + 1 ≤ k)
    (link : formulaRank links + 2 ≤ k) :
    formulaRank (certificate B links) + 2 ≤ k := by
  have rule : formulaRank (atNames (inductionF (invariantF B)) fixed) + 2 ≤ k := by
    have h := Line.Ground.forceRank (inductionF (invariantF B)) fixed
    rw [Line.Ground.depth_induction,invariantF,GraphKit.depth,GraphKit.depth] at h
    unfold Line.Ground.allCost at room
    exact (Nat.add_le_add_right h 2).trans (by omega)
  have n (i : Fin 11) : formulaRank (named (field 3) (field i)) + 2 ≤ k :=
    (Nat.add_le_add_right (named_rank _ _) 2).trans (by omega)
  have pack (p q : Form Env) (a : formulaRank p + 2 ≤ k) (b : formulaRank q + 2 ≤ k) :
      formulaRank (p.conj q) + 2 ≤ k := by rw [formulaRank]; omega
  exact pack _ _ (n 8) (pack _ _ (n 9) (pack _ _ (n 10) (pack _ _ rule link)))

abbrev laws (links : Form Env) := certificate Line.acceptable links

private theorem covers {B : HF.Formula 1} (h : GraphKit.depth B ≤ 2^250) :
    Line.Ground.allCost B + 1 ≤ 2^256 :=
  le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Line.Ground.depth_line h) 7)) 363) 1)
    (by decide : 363 + 16 * (2^250 + 970 + 7) + 1 ≤ 2^256)
open Source.Forcing.Realize.Critical

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
