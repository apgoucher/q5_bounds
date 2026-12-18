import Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic

/-! # The ground induction instance for a restricted forcing test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

abbrev F := 2^245 + 972
abbrev D := 2^252

/-- The quantified name must be live, while the right side of forced
equality may be any ground set. -/
def compareAt (w : Site n) (x p y : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (named w y).imp ((eqAt w p y x).imp (tr w p (Fin.cases y σ) φ))

def atCondition (w : Site n) (q x p : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (valid w p).imp ((edge w p q).imp
    (.all (compareAt (w.map Fin.succ) x.succ p.succ 0 (Fin.succ ∘ σ) φ)))

def claim (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (atCondition (w.map Fin.succ) q.succ x.succ 0 (Fin.succ ∘ σ) φ)

def childClaims (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  let w' := (w.map Fin.succ).map Fin.succ
  HF.Formula.all (.all ((Atoms.EqLogic.active w' 0 1 x.succ.succ).imp
    (claim w' q.succ.succ 1 (Fin.succ ∘ Fin.succ ∘ σ) φ)))

def stepFormula (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all ((childClaims (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ).imp
    (claim (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ))

def total (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (claim (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ)

def ruleAt (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  (stepFormula w q σ φ).imp (total w q σ φ)

/-- Universally close the base condition of the induction, leaving the
site and the parameters of the invariant in the original slots. -/
def rule (w : Site n) (σ : Fin r → Fin n) (φ : HF.Formula (r+1)) :=
  HF.Formula.all (ruleAt (w.map Fin.succ) 0 (Fin.succ ∘ σ) φ)

theorem mapCases (f : Fin n → Fin m) (y : Fin n) (σ : Fin r → Fin n) :
    f ∘ Fin.cases y σ = Fin.cases (f y) (f ∘ σ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem renCompare (f : Fin n → Fin m) :
    rename f (compareAt w x p y σ φ) =
      compareAt (w.map f) (f x) (f p) (f y) (f ∘ σ) φ := by
  rw [compareAt,rename,rename,renEq,tr,Line.Ground.renameTranslate,mapCases]
  rfl

theorem renAtCondition (f : Fin n → Fin m) :
    rename f (atCondition w q x p σ φ) =
      atCondition (w.map f) (f q) (f x) (f p) (f ∘ σ) φ := by
  rw [atCondition,rename,rename,rename,renCompare]
  rfl

theorem renClaim (f : Fin n → Fin m) :
    rename f (claim w q x σ φ) = claim (w.map f) (f q) (f x) (f ∘ σ) φ := by
  rw [claim,rename,renAtCondition]
  rfl

theorem renChildren (f : Fin n → Fin m) :
    rename f (childClaims w q x σ φ) = childClaims (w.map f) (f q) (f x) (f ∘ σ) φ := by
  rw [childClaims,rename,rename,rename,renClaim]
  rfl

theorem renStep (f : Fin n → Fin m) :
    rename f (stepFormula w q σ φ) = stepFormula (w.map f) (f q) (f ∘ σ) φ := by
  rw [stepFormula,rename,rename,renChildren,renClaim]
  rfl

theorem renTotal (f : Fin n → Fin m) :
    rename f (total w q σ φ) = total (w.map f) (f q) (f ∘ σ) φ := by
  rw [total,rename,renClaim]
  rfl

theorem renRuleAt (f : Fin n → Fin m) :
    rename f (ruleAt w q σ φ) = ruleAt (w.map f) (f q) (f ∘ σ) φ := by
  rw [ruleAt,rename,renStep,renTotal]
  rfl

theorem carryChildren (i : Force.extend f Γ Δ) (h : Pf Γ (childClaims w q x σ φ) d) :
    Pf Δ (childClaims (w.map f) (f q) (f x) (f ∘ σ) φ) d := by
  rw [← renChildren]
  exact carry i h

theorem carryName (i : Force.extend f Γ Δ) (h : Pf Γ (named w y) d) :
    Pf Δ (named (w.map f) (f y)) d := carry i h

theorem claimDepth (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (claim w q x σ φ) ≤ 2^249 := by
  let w' := (w.map Fin.succ).map Fin.succ
  have a : depth (tr w' (Fin.succ (0 : Fin (n+1))) (Fin.cases 0 (Fin.succ ∘ Fin.succ ∘ σ)) φ) ≤ 86+4*depth φ :=
    Line.Ground.depth_bound ..
  have b := Atoms.EqLogic.eqDepth w' (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ
  simp only [claim,atCondition,compareAt,depth,valid,named,Atoms.EqLogic.edgeDepth]
  dsimp only [w'] at a b
  unfold F at h
  omega

theorem childrenDepth (w : Site n) (q x : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (childClaims w q x σ φ) ≤ 2^249+3 := by
  let w' := (w.map Fin.succ).map Fin.succ
  have a := claimDepth w' q.succ.succ 1 (Fin.succ ∘ Fin.succ ∘ σ) h
  have b := Atoms.EqLogic.activeDepth w' 0 1 x.succ.succ
  dsimp only [w'] at a b
  simp only [childClaims,depth]
  omega

theorem stepDepth (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (stepFormula w q σ φ) ≤ 2^249+5 := by
  have a := claimDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h
  have b := childrenDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h
  simp only [stepFormula,depth]
  omega

theorem totalDepth (w : Site n) (q : Fin n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (total w q σ φ) ≤ 2^249+1 :=
  Nat.succ_le_succ (claimDepth (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) h)

theorem ruleDepth (w : Site n) (σ : Fin r → Fin n) (h : depth φ ≤ F) :
    depth (rule w σ φ) ≤ 2^249+7 := by
  have a := stepDepth (w.map Fin.succ) 0 (Fin.succ ∘ σ) h
  have b := totalDepth (w.map Fin.succ) 0 (Fin.succ ∘ σ) h
  simp only [rule,ruleAt,depth]
  omega

theorem specializeClaim (h : depth φ ≤ F) (c : Pf Γ (claim w q x σ φ) d)
    (v : Pf Γ (valid w p) e) (l : Pf Γ (edge w p q) e)
    (u : Pf Γ (named w y) e) (t : Pf Γ (eqAt w p y x) e) :
    Pf Γ (tr w p (Fin.cases y σ) φ) (max d e+8) := by
  have a := claimDepth w q x σ h
  have one := (c.allE p).enlarge (max_le le_rfl
    (show price (claim w q x σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renAtCondition] at one
  have f := ap (ap one v) l
  have cap : price (.all (compareAt (w.map Fin.succ) x.succ p.succ 0 (Fin.succ ∘ σ) φ)) ≤ K := by
    have g : depth (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) φ) ≤
      86+4*depth φ := Line.Ground.depth_bound ..
    have b := Atoms.EqLogic.eqDepth (w.map Fin.succ) p.succ 0 x.succ
    simp only [price,compareAt,depth,named,K]
    unfold F at h
    omega
  have two := (f.allE y).enlarge (max_le le_rfl cap) le_rfl
  rw [renCompare] at two
  exact pad (ap (ap two u) t) (by omega)

theorem specializeChild (h : depth φ ≤ F) (c : Pf Γ (childClaims w q x σ φ) d)
    (a : Pf Γ (Atoms.EqLogic.active w p z x) e) :
    Pf Γ (claim w q z σ φ) (max d e+5) := by
  have b := childrenDepth w q x σ h
  have one := (c.allE z).enlarge (max_le le_rfl
    (show price (childClaims w q x σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [rename,rename,renClaim] at one
  have cap : price (.all ((Atoms.EqLogic.active (w.map Fin.succ) 0 z.succ x.succ).imp
      (claim (w.map Fin.succ) q.succ z.succ (Fin.succ ∘ σ) φ))) ≤ K := by
    have g := claimDepth (w.map Fin.succ) q.succ z.succ (Fin.succ ∘ σ) h
    have r := Atoms.EqLogic.activeDepth (w.map Fin.succ) 0 z.succ x.succ
    simp only [price,depth,K]
    omega
  have two := (one.allE p).enlarge (max_le le_rfl cap) le_rfl
  rw [rename,renClaim] at two
  exact pad (ap two a) (by omega)

theorem specializeTotal (h : depth φ ≤ F) (c : Pf Γ (total w q σ φ) d) (x : Fin n) :
    Pf Γ (claim w q x σ φ) (d+2) := by
  have b := totalDepth w q σ h
  have one := (c.allE x).enlarge (max_le le_rfl
    (show price (total w q σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renClaim] at one
  exact one

theorem specializeRule (h : depth φ ≤ F) (c : Pf Γ (rule w σ φ) d) (q : Fin n) :
    Pf Γ (ruleAt w q σ φ) (d+2) := by
  have b := ruleDepth w σ h
  have one := (c.allE q).enlarge (max_le le_rfl
    (show price (rule w σ φ) ≤ K by unfold price K; omega)) le_rfl
  rw [renRuleAt] at one
  exact one

theorem renRule (f : Fin n → Fin m) :
    rename f (rule w σ φ) = rule (w.map f) (f ∘ σ) φ := by
  rw [rule,rename,renRuleAt]
  rfl

end Q5Bounds.Frontend.SetProof.Foundation
end
