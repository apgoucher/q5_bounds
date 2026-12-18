import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparation

/-! # Opening and applying each filter's membership equivalence

Specialize the universal law at a candidate x. Its projections respectively
supply the bound and the test, or turn those two premises into membership.
The existential elimination also exposes the description itself to a proof
with further hypotheses or variables.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Force (pad ap)
variable {k : Filter} {r : Nat}

private theorem cost {q : HF.Formula n} (t : depth q ≤ 100) : price q ≤ K := by
  unfold price K; omega

theorem atPoint (h : Pf Γ (describe k A B C H) d) (x : Fin n) :
    Pf Γ (point k A B C H x) (d+2) := by
  unfold describe at h
  have u := h.allE x
  rw [renPoint] at u
  exact u.enlarge (max_le le_rfl (cost ((descDepth ..).trans (by decide)))) le_rfl

theorem takeSelected (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (selected k A B C x) (max (d+26) e + 1) :=
  ap ((atPoint h x).left (cost ((pointDepth ..).trans (by decide)))) v

theorem takeBound (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (.mem x A) (max (d+26) e + 25) :=
  (takeSelected h v).left (cost ((selectedDepth ..).trans (by decide)))

theorem takeTest (h : Pf Γ (describe k A B C H) d) (v : Pf Γ (.mem x H) e) :
    Pf Γ (test k B C x) (max (d+26) e + 25) :=
  (takeSelected h v).right (cost ((selectedDepth ..).trans (by decide)))

theorem put (h : Pf Γ (describe k A B C H) d)
    (a : Pf Γ (.mem x A) e) (t : Pf Γ (test k B C x) r) :
    Pf Γ (.mem x H) (max (d+26) (max e r+24) + 1) :=
  ap ((atPoint h x).right (cost ((pointDepth ..).trans (by decide))))
    (a.andI t (cost ((selectedDepth ..).trans (by decide))))

def branch (Γ : List (HF.Formula n)) (k : Filter) (A B C : Fin n) :=
  describe k A.succ B.succ C.succ 0 :: Γ.map (rename Fin.succ)

theorem useFilter {q : HF.Formula n} (h : Pf Γ (separate k A B C) d)
    (r : price q + 64 ≤ K)
    (body : let Ξ := branch Γ k A B C
      Force.extend Fin.succ Γ Ξ →
      Pf Ξ (describe k A.succ B.succ C.succ 0) 0 →
      Pf Ξ (rename Fin.succ q) e) :
    Pf Γ q (max d e + 48) := by
  have a : price (separate k A B C) + 64 ≤ K := by
    have s := sepDepth k A B C
    unfold price K; omega
  exact h.exE (body Atoms.Mem.bind (Force.get List.mem_cons_self)) a r

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
