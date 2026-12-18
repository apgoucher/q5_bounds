import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationRead
import Q5Bounds.Q5.Lower.Frontend.CodeNumberCasesBase

/-! # Totality from the local inductiveness of the separated domain

Open D once and assume its description. The remaining local obligation
is that D contains an empty set and is closed under successors. Given this
obligation, specialize the definition of number at D. Each number x now
belongs to D and satisfies the entire test. Generalize over x before
eliminating D to keep the bound L and both uniqueness clauses available.
For Total, forget membership in L by projecting the second conjunct of
the existential witness.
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

open Force (ap pad get carry)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W L D : Fin n}

def covered (W L : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (domain W.succ L.succ 0))

theorem renCovered (f : Fin n → Fin m) (W L : Fin n) :
    rename f (covered W L) = covered (f W) (f L) := by
  rw [covered,rename,rename,Line.rename_number,renDomain]; rfl

theorem coveredDepth (W L : Fin n) : depth (covered W L) = 66 := by
  rw [covered,depth,depth,domainDepth]
  rfl

theorem applyCoverage (h : Pf Γ (covered W L) d) (num : Pf Γ (number x) 512) :
    Pf Γ (domain W L x) (max (d+2) 512+1) := by
  have r : price (covered W L) ≤ K := by rw [price,coveredDepth]; decide
  unfold covered at h
  have t := h.allE x
  rw [rename,Line.rename_number,renDomain] at t
  exact ap (t.enlarge (max_le le_rfl r) le_rfl) num

theorem fromInduction (h : Pf Γ (describe .domain W W L D) 0)
    (i : Pf Γ (NumberCases.induct D) d) :
    Pf Γ (covered W L) (max d 26 + 32) := by
  let q := number (0 : Fin (n+1))
  let Ξ := q :: Γ.map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=Γ) (a:=q)
  have a : Pf Ξ q 0 := get List.mem_cons_self
  have t : Pf Ξ ((NumberCases.induct D.succ).imp (.mem 0 D.succ)) 2 :=
    (a.allE D.succ).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have k : Pf Ξ (NumberCases.induct D.succ) d := carry j i
  have v : Pf Ξ (domain W.succ L.succ 0) (max 26 (max 2 d + 1) + 25) :=
    takeTest (carryDescription j h) (ap t k)
  apply v.impI.allI.enlarge _ (by omega)
  simp only [q,price,depth,domainDepth,K]
  have b : depth (number (0 : Fin (n+1))) = 19 := rfl
  omega

/-- Inductiveness is required only in the one context opened by Separation. -/
theorem Inputs.coverage (a : Inputs Ω) (h : Atoms.Equation.Closed Γ Ω)
    (i : Pf (branch Γ .domain W W L) (NumberCases.induct 0) d) :
    Pf Γ (covered W L) (max d 26 + 80) := by
  have r : price (covered W L) + 64 ≤ K := by rw [price,coveredDepth]; decide
  apply pad (useFilter (a.domainAt h W L) r (e:=max d 26+32) ?_) (by omega)
  intro _ _ g
  rw [renCovered]
  exact fromInduction g i

theorem checkInLevel (u : Pf Γ (domain W L x) d) : Pf Γ (hasCheck L x) (d+48) := by
  have r : price (domain W L x) ≤ K := by rw [price,domainDepth]; decide
  have v := u.right r
  apply v.left
  unfold domain price at r
  rw [depth_and] at r
  unfold price K
  unfold K at r
  omega

theorem forgetLevel (b : Pf Γ (hasCheck L x) d) :
    Pf Γ (ex (checkAt 0 x.succ)) (max d 36+48) := by
  let witness := andF (HF.Formula.mem 0 L.succ) (checkAt 0 x.succ)
  let Ξ := witness :: Γ.map (rename Fin.succ)
  have g : Pf Ξ witness 0 := get List.mem_cons_self
  have r : price witness ≤ K := by
    simp only [price,witness,depth_and,depth,checkHeight]; decide
  have s : price (ex witness) + 64 ≤ K := by
    simp only [price,depth_ex,witness,depth_and,depth,checkHeight]; decide
  have t : price (ex (checkAt 0 x.succ)) + 64 ≤ K := by
    rw [price,depth_ex,checkHeight]; decide
  exact b.exE ((g.right r).exFresh (by omega)) s t

theorem totalOfCovered (h : Pf Γ (covered W L) d) (room : d + 1024 ≤ J) :
    Total Γ := by
  intro m Δ f i x num
  have g := carry i h
  rw [renCovered] at g
  apply pad (forgetLevel (checkInLevel (applyCoverage g num)))
  unfold J at room ⊢
  omega

theorem Inputs.total (a : Inputs Ω) (h : Atoms.Equation.Closed Γ Ω)
    (i : Pf (branch Γ .domain W W L) (NumberCases.induct 0) (2^244)) :
    Total Γ :=
  totalOfCovered (a.coverage h i) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
