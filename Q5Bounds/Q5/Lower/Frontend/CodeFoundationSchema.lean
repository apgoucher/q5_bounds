import Q5Bounds.Q5.Lower.Frontend.CodeForceHit

/-! # Ground induction on active children for atomic equality -/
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

namespace AtomicInduction

structure Predicate where
  test : ∀ {n}, Site n → Fin n → HF.Formula n
  move : ∀ {n m} (f : Fin n → Fin m) (w : Site n) (x : Fin n),
    rename f (test w x) = test (w.map f) (f x)
  small : ∀ {n} (w : Site n) (x : Fin n), depth (test w x) ≤ 100

variable {A : Predicate}

def childrenAt (A : Predicate) (w : Site n) (x z : Fin n) :=
  HF.Formula.all ((Atoms.EqLogic.active (w.map Fin.succ) 0 z.succ x.succ).imp
    (A.test (w.map Fin.succ) z.succ))

def childIH (A : Predicate) (w : Site n) (x : Fin n) :=
  HF.Formula.all (childrenAt A (w.map Fin.succ) x.succ 0)

def progressFor (A : Predicate) (w : Site n) :=
  HF.Formula.all ((childIH A (w.map Fin.succ) 0).imp (A.test (w.map Fin.succ) 0))

def instanceFor (A : Predicate) (w : Site n) :=
  (progressFor A w).imp (.all (A.test (w.map Fin.succ) 0))

theorem moveAt (f : Fin n → Fin m) :
    rename f (childrenAt A w x z) = childrenAt A (w.map f) (f x) (f z) := by
  rw [childrenAt,rename,rename,A.move]
  rfl

theorem moveIH (f : Fin n → Fin m) :
    rename f (childIH A w x) = childIH A (w.map f) (f x) := by
  rw [childIH,rename,moveAt]
  rfl

theorem carryIH (i : Force.extend f Γ Δ) (h : Pf Γ (childIH A w x) d) :
    Pf Δ (childIH A (w.map f) (f x)) d := by
  rw [← moveIH]
  exact carry i h

theorem atDepth (A : Predicate) (w : Site n) (x z : Fin n) :
    depth (childrenAt A w x z) ≤ 102 := by
  have b := A.small (w.map Fin.succ) z.succ
  have c := Atoms.EqLogic.activeDepth (w.map Fin.succ) 0 z.succ x.succ
  simp only [childrenAt,depth]
  omega

theorem ihDepth (A : Predicate) (w : Site n) (x : Fin n) :
    depth (childIH A w x) ≤ 103 :=
  Nat.succ_le_succ (atDepth A (w.map Fin.succ) x.succ 0)

theorem schemaDepth (A : Predicate) (w : Site n) :
    depth (instanceFor A w) ≤ 106 := by
  have a := ihDepth A (w.map Fin.succ) 0
  have b := A.small (w.map Fin.succ) 0
  simp only [instanceFor,progressFor,depth]
  omega

theorem atChild (ih : Pf Γ (childIH A w x) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p z x) 512) : Pf Γ (A.test w z) 517 := by
  have one := (ih.allE z).enlarge
    (max_le le_rfl (Atoms.Mem.cap (ihDepth A w x) (by decide))) le_rfl
  rw [moveAt] at one
  have two := (one.allE p).enlarge
    (max_le le_rfl (Atoms.Mem.cap (atDepth A w x z) (by decide))) le_rfl
  rw [rename,A.move] at two
  exact ap two act

theorem useSchema (h : Pf Γ (instanceFor A w) (2^243))
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (childIH A (w.map f) x) 512 →
      Pf Δ (A.test (w.map f) x) (2^243)) (x : Fin n) :
    Pf Γ (A.test w x) (2^243+9) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=childIH A (w.map Fin.succ) 0)
  have u := body i 0 (get List.mem_cons_self)
  have v := A.small (w.map Fin.succ) 0
  have s : Pf Γ (progressFor A w) (2^243+6) := by
    apply u.impI.allI.enlarge _ le_rfl
    have a := ihDepth A (w.map Fin.succ) 0
    simp only [price,depth,K]
    omega
  have j := ((ap h s).allE x).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [A.move] at j
  exact j

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
