import Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueBase
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Ordinary membership induction comparing two arbitrary check graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

open Line.Ground (inductionF progressiveF beforeF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def same (a y z : Fin n) : HF.Formula n :=
  (checkAt y a).imp ((checkAt z a).imp (.eq y z))

def against (a y : Fin n) : HF.Formula n := .all (same a.succ y.succ 0)

def claim (a : Fin n) : HF.Formula n := .all (against a.succ 0)

def earlier (a : Fin n) : HF.Formula n := .all (.imp (.mem 0 a.succ) (claim 0))

def stage (n : Nat) : HF.Formula n := .all (.imp (earlier 0) (claim 0))

def predicate : HF.Formula 1 := claim 0

def ax : HF.Formula 0 := inductionF predicate

theorem renSame (f : Fin n → Fin m) (a y z : Fin n) :
    rename f (same a y z) = same (f a) (f y) (f z) := by
  rw [same,rename,renCheck,rename,renCheck]; rfl

theorem renAgainst (f : Fin n → Fin m) (a y : Fin n) :
    rename f (against a y) = against (f a) (f y) := by
  rw [against,rename,renSame]; rfl

theorem renClaim (f : Fin n → Fin m) (a : Fin n) :
    rename f (claim a) = claim (f a) := by
  rw [claim,rename,renAgainst]; rfl

theorem renEarlier (f : Fin n → Fin m) (a : Fin n) :
    rename f (earlier a) = earlier (f a) := by
  rw [earlier,rename,rename,renClaim]; rfl

theorem sameDepth (a y z : Fin n) : depth (same a y z) ≤ 432 := by
  have u := checkDepth y a
  have v := checkDepth z a
  simp only [same,depth]
  omega

theorem againstDepth (a y : Fin n) : depth (against a y) ≤ 433 :=
  Nat.add_le_add_right (sameDepth a.succ y.succ 0) 1

theorem claimDepth (a : Fin n) : depth (claim a) ≤ 434 :=
  Nat.add_le_add_right (againstDepth a.succ 0) 1

private theorem room {P : HF.Formula n} (h : depth P ≤ 500) : price P ≤ K := by
  unfold price K
  omega

variable {Ω : List (HF.Formula 1)}

/-- Both premises are closed sentences. The induction predicate needs only
    its subject slot. Extensionality applies to the two graph outputs. -/
def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput ax :: closedAtInput (PureZFCore.sentence .extensionality) :: Ω

theorem insert (h : Background Ω) : Background (augment Ω) := by
  have s := h.consClosed GroundMatrix.Equality.extensionality (by decide) (by decide)
  exact s.consClosed (Foundation.ordinary predicate (by decide)
    ((claimDepth 0).trans (by decide))) le_rfl le_rfl

theorem useClaim (c : Pf Γ (claim a) d)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf Γ (.eq y z) (max d 512+6) := by
  have i := (c.allE y).enlarge (max_le le_rfl (room ((claimDepth a).trans (by decide)))) le_rfl
  rw [renAgainst] at i
  change Pf Γ (against a y) (d+2) at i
  have j := (i.allE z).enlarge (max_le le_rfl (room ((againstDepth a y).trans (by decide)))) le_rfl
  rw [renSame] at j
  change Pf Γ (same a y z) (d+4) at j
  exact pad (ap (ap j u) v) (by omega)

theorem useEarlier (h : Pf Γ (earlier a) 512) : Earlier Γ a := by
  intro m Δ f i b y z mem u v
  have t := carry i h
  rw [renEarlier] at t
  have s := claimDepth (0 : Fin (m+1))
  have p := (t.allE b).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at p
  exact pad (useClaim (ap p mem) u v) (by decide)

theorem progress (s : Step Γ) : Pf Γ (stage n) (2^243+18) := by
  let D := earlier (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let Q := checkAt 0 (2 : Fin (n+3)) :: checkAt 1 2 :: R.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (List.mem_map_of_mem h)
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R Q := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have old : Earlier D 0 := useEarlier (get List.mem_cons_self)
  have h : Pf Q (.eq 1 0) (2^243) := s (comp i (comp j k)) 2 1 0
    (old.map (comp j k)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have g : Pf D (claim 0) (2^243+12) := by
    apply h.impI.impI.allI.allI.enlarge _ le_rfl
    have l := checkDepth (1 : Fin (n+3)) 2
    have r := checkDepth (0 : Fin (n+3)) 2
    simp only [price,depth,K]
    omega
  apply g.impI.allI.enlarge _ le_rfl
  have l := claimDepth (0 : Fin (n+1))
  have r := claimDepth (0 : Fin (n+2))
  simp only [price,earlier,depth,K]
  omega

theorem run (s : Step Γ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (.all (claim 0)) (2^243+19) := by
  have h : Pf Γ (rename Fin.elim0 (inductionF predicate)) 0 := get law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have i : Pf Γ ((stage n).imp (.all (claim 0))) 0 := h
  exact ap i (progress s)

theorem ofStep (s : Step Γ) (law : Order.closed n ax ∈ Γ) : Small Γ := by
  have h := run s law
  intro m Δ f i a y z u v
  have g := carry i h
  rw [rename,renClaim] at g
  have l := claimDepth (0 : Fin (m+1))
  change Pf Δ (.all (claim 0)) (2^243+19) at g
  have t := (g.allE a).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at t
  exact pad (useClaim t u v) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
