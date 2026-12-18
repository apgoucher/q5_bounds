import Q5Bounds.Q5.Lower.Frontend.CodeDecide

/-! # Extensionality on names closed under active children -/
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

open Atoms.EqLogic (included lower liftLower introLower selectChild liftChild introChild)

/-- A name in the domain brings its active children into that domain. -/
def NameClosure (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (valid (w.map f) p) 512 → Pf Δ (named (w.map f) x) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p y x) 512 → Pf Δ (named (w.map f) y) H

theorem NameClosure.map (h : NameClosure Γ w) (i : Force.extend f Γ Δ) :
    NameClosure Δ (w.map f) := fun j => h (comp i j)

/-- Test inclusion only at live names in the actual stronger condition. -/
def InclusionTest (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q b, Pf Δ (valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (named (w.map f) b) H → Pf Δ (memAt (w.map f) q b (f x)) H →
      Pf Δ (memAt (w.map f) q b (f y)) (2^247)

theorem InclusionTest.inclusion (h : InclusionTest Γ w p x y)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (l : Pf Γ (named w x) 512) :
    Pf Γ (included w p x y) (2^247+14) := by
  have i := liftLower Γ w p
  have j := liftChild (lower Γ w p) (w.map Fin.succ) 0 x.succ
  have v : Pf (lower Γ w p) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (lower Γ w p) (edge (w.map Fin.succ) 0 p.succ) 512 := get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (lower Γ w p) (w.map Fin.succ) 0 x.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have c := C k (Fin.succ 0) x.succ.succ 0 v' (carry k l) act
  have b := h k (Fin.succ 0) 0 v' (carryEdge j r) c
    (pad (childMember (A.map k) v' act) (by decide))
  have body := introChild (Γ:=lower Γ w p) (w:=w.map Fin.succ) (q:=0) (x:=x.succ)
    (y:=y.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=y) body

theorem equalByMembers (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (r : Pf Γ (named w y) 512)
    (a : InclusionTest Γ w p x y) (b : InclusionTest Γ w p y x) :
    Pf Γ (eqAt w p x y) (2^247+24) := by
  let D := included w p y x :: included w p x y :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf D (eqAt w p x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=x) (y:=y) (w:=w) (A.map i).expand (carryValid i v)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp (a.inclusion A C l)).mp (b.inclusion A C r)).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p x y
  have k := Atoms.EqLogic.inclDepth w p y x
  have s := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,K]; omega

end Q5Bounds.Frontend.SetProof.Decide
end
