import Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks
import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierEnd
import Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck

/-! # Ground induction for the forcing translation of the number test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

attribute [local irreducible] Force.tr

namespace Numericity
open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def atCheck (w : Site n) (p a x : Fin n) :=
  (checkAt x a).imp ((named w x).imp (numeric w p x))

def claim (w : Site n) (p a : Fin n) :=
  (number a).imp (.all (atCheck (w.map Fin.succ) p.succ a.succ 0))

def earlier (w : Site n) (p a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) p.succ 0))

def allChecks (w : Site n) (p : Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) p.succ 0)

theorem renNumeric (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (numeric w p x) = numeric (w.map f) (f p) (f x) := by
  rw [numeric,tr,Line.Ground.renameTranslate,numeric,tr]; rfl

theorem renAt (f : Fin n → Fin m) (w : Site n) (p a x : Fin n) :
    rename f (atCheck w p a x) = atCheck (w.map f) (f p) (f a) (f x) := by
  rw [atCheck,rename,renCheck,rename,renNumeric]; rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p a : Fin n) :
    rename f (claim w p a) = claim (w.map f) (f p) (f a) := by
  rw [claim,rename,Line.rename_number,rename,renAt]; rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p a : Fin n) :
    rename f (earlier w p a) = earlier (w.map f) (f p) (f a) := by
  rw [earlier,rename,rename,renClaim]; rfl

theorem atDepth (w : Site n) (p a x : Fin n) : depth (atCheck w p a x) ≤ 5000 := by
  have h := numericDepth w p x
  have b := checkDepth x a
  simp only [atCheck,depth,named]; omega

theorem claimDepth (w : Site n) (p a : Fin n) : depth (claim w p a) ≤ 5010 := by
  have h := atDepth (w.map Fin.succ) p.succ a.succ 0
  have b : depth (number a) ≤ 1000 := of_decide_eq_true rfl
  simp only [claim,depth]; omega

theorem room {P : HF.Formula n} (h : depth P ≤ 10000) : price P ≤ K := by
  unfold price K; omega

variable {b : Fin n}

theorem useClaim (u : Pf Γ (claim w p a) d) (na : Pf Γ (number a) 512)
    (chk : Pf Γ (checkAt x a) 512) (live : Pf Γ (named w x) 512) :
    Pf Γ (numeric w p x) (max d 512+8) := by
  have s := atDepth (w.map Fin.succ) p.succ a.succ 0
  have q := ((ap u na).allE x).enlarge
    (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renAt] at q
  exact pad (ap (ap q chk) live) (by omega)

theorem useEarlier (h : Pf Γ (earlier w p a) 512)
    (mem : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (chk : Pf Γ (checkAt y b) 512) (live : Pf Γ (named w y) 512) :
    Pf Γ (numeric w p y) 530 := by
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (h.allE b).enlarge
    (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  exact pad (useClaim (ap q mem) num chk live) (by decide)

/-- Split a ground number and its live check. The old world can be
    renamed when opening the two new witnesses in the successor case.
    No forced arithmetic is among these premises. -/
def Cases (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a x, Pf Δ (number a) 512 → Pf Δ (checkAt x a) 512 →
      ∀ u : HF.Formula m, depth u ≤ 5000 →
      (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
        EmptyAt Θ ((w.map f).map g) (g x) → Pf Θ (rename g u) (2^249)) →
      (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
        ∀ b y, Pf Θ (.mem b (g a)) 512 → Pf Θ (number b) 512 →
          Pf Θ (checkAt y b) 512 → Pf Θ (named ((w.map f).map g) y) 512 →
          Extension Θ ((w.map f).map g) y (g x) → Pf Θ (rename g u) (2^249)) →
      Pf Δ u (2^250)

theorem Cases.map (h : Cases Γ w) (i : Force.extend f Γ Δ) :
    Cases Δ (w.map f) := fun j => h (comp i j)

theorem advance (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (earlier w p a) 512)
    (na : Pf Γ (number a) 512) (chk : Pf Γ (checkAt x a) 512)
    (l : Pf Γ (named w x) 512) : Pf Γ (numeric w p x) (2^250) := by
  apply c (Atoms.EqLogic.keep (fun _ i => i)) a x na chk _ ((numericDepth ..).trans (by decide))
  · intro m Δ f i z
    rw [renNumeric]
    exact pad (numericEmpty (A.map i) (C.map i) (f p) (carry i l) z) (by decide)
  · intro m Δ f i b y mem nb read live step
    have prev := carry i h
    rw [renEarlier] at prev
    rw [renNumeric]
    have hy := useEarlier prev mem nb read live
    exact pad (numericSucc (A.map i) (C.map i) (carryValid i v) (carry i l) live
      step hy) (by decide)

def stage (w : Site n) (p : Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) p.succ 0) (claim (w.map Fin.succ) p.succ 0))

theorem progress (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) : Pf Γ (stage w p) (2^250+16) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let E := earlier w' p.succ 0
  let D := number 0 :: E :: Γ.map (rename Fin.succ)
  let R := named w'' 0 :: checkAt 0 1 :: D.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have j : Force.extend Fin.succ D R := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have eh : Pf D (earlier w' p.succ 0) 512 := get (.tail _ List.mem_cons_self)
  have nh : Pf D (number 0) 512 := get List.mem_cons_self
  have a := carry j eh
  have b := carry j nh
  rw [renEarlier] at a
  rw [Line.rename_number] at b
  have ck : Pf R (checkAt 0 1) 512 := get (.tail _ List.mem_cons_self)
  have nm : Pf R (named w'' 0) 512 := get List.mem_cons_self
  have k := comp i j
  have val := carryValid k v
  have out := advance (A.map k) (C.map k) (c.map k) val a b ck nm
  change Pf R (numeric w'' p.succ.succ 0) (2^250) at out
  have at0 : Pf (D.map (rename Fin.succ)) (atCheck w'' p.succ.succ 1 0) (2^250+4) := by
    apply out.impI.impI.enlarge _ le_rfl
    have h := checkDepth (0 : Fin (n+2)) 1
    have t := numericDepth w'' p.succ.succ 0
    simp only [price,named,depth,K]
    omega
  have r : Pf (E :: Γ.map (rename Fin.succ)) (claim w' p.succ 0) (2^250+10) := by
    apply at0.allI.impI.enlarge _ le_rfl
    have s := atDepth w'' p.succ.succ 1 0
    have t : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
    simp only [price,depth,K]
    omega
  apply r.impI.allI.enlarge _ le_rfl
  have a := claimDepth w' p.succ 0
  have b := claimDepth w'' p.succ.succ 0
  simp only [price,depth,K,E,earlier,w'',w'] at a b ⊢
  omega

/-- The only parameters of this instance of ground induction are the
    site and condition. No code or input number occurs in the axiom. -/
def predicate : HF.Formula 5 := claim ⟨1,2,3⟩ 4 0

def ax : HF.Formula 0 := close (inductionF predicate)

theorem predDepth : depth predicate ≤ 5010 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (s : Background Ω) :
    Background (closedAtInput ax :: Ω) :=
  s.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem run (A : Foundation.Data Γ w) (C : NameClosure Γ w) (c : Cases Γ w)
    (v : Pf Γ (valid w p) 512) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w p) (2^250+17) := by
  let f : Fin 4 → Fin n := Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (fun _ : Fin 1 => p)))
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have s : Pf Γ ((stage w p).imp (allChecks w p)) 8 := h
  exact ap s (progress A C c v)

theorem consequence (u : Pf Γ (allChecks w p) (2^250+17))
    (na : Pf Γ (number a) J) (chk : Pf Γ (checkAt x a) J)
    (l : Pf Γ (named w x) J) : Pf Γ (numeric w p x) (2^251) := by
  have s := claimDepth (w.map Fin.succ) p.succ 0
  have q := (u.allE a).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  change Pf Γ (claim w p a) (2^250+17+2) at q
  have b := atDepth (w.map Fin.succ) p.succ a.succ 0
  have i := ((ap q na).allE x).enlarge
    (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renAt] at i
  exact pad (ap (ap i chk) l) (by decide)

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
