import Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic

/-! # Eliminating the two witnesses in a membership test -/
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

open Atoms.Mem (link hit sample found linkDepth sampleDepth foundDepth cap cheap useMem bind)

theorem hitEq (w : Site n) (p x y : Fin n) :
    hit w p x y = ex (andF (Atoms.EqLogic.active (w.map Fin.succ) p.succ 0 y.succ)
      (eqAt (w.map Fin.succ) p.succ x.succ 0)) := rfl

theorem carryMem (i : Force.extend f Γ Δ) (h : Pf Γ (memAt w p x y) d) :
    Pf Δ (memAt (w.map f) (f p) (f x) (f y)) d := by
  rw [← renMem]
  exact carry i h

theorem openHit (h : Pf Γ (hit w p x y) d)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z, Pf Δ (Atoms.EqLogic.active (w.map f) (f p) z (f y)) 512 →
        Pf Δ (eqAt (w.map f) (f p) (f x) z) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d e + 48) := by
  rw [hitEq] at h
  let pair := andF (Atoms.EqLogic.active (w.map Fin.succ) p.succ 0 y.succ)
    (eqAt (w.map Fin.succ) p.succ x.succ 0)
  have pd : depth pair ≤ 96 := by
    have a := Atoms.EqLogic.activeDepth (w.map Fin.succ) p.succ 0 y.succ
    have b := Atoms.EqLogic.eqDepth (w.map Fin.succ) p.succ x.succ 0
    unfold pair
    rw [depth_and]
    omega
  have b : Pf (pair :: Γ.map (rename Fin.succ)) pair 0 := get List.mem_cons_self
  have c := cap pd (by decide)
  have no := body (bind (Γ:=Γ) (a:=pair)) 0 (pad (b.left c) (by decide))
    (pad (b.right c) (by decide))
  have ed : depth (ex pair) ≤ 100 := by rw [GraphKit.depth_ex]; omega
  exact h.exE (q:=.bot) no (cheap ed (by decide)) (by change 24 + 64 ≤ K; decide)

theorem openFound (h : Pf Γ (found w p x y) d)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ u z, Pf Δ (valid (w.map f) u) 512 →
        Pf Δ (edge (w.map f) u (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) u z (f y)) 512 →
        Pf Δ (eqAt (w.map f) u (f x) z) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d e + 120) := by
  have i := bind (Γ:=Γ) (a:=sample w p x y)
  have a : Pf (sample w p x y :: Γ.map (rename Fin.succ)) (sample w p x y) 0 :=
    get List.mem_cons_self
  have c := cap (sampleDepth w p x y) (by decide)
  have l := a.left c
  have t := cap (linkDepth (w.map Fin.succ) 0 p.succ) (by decide)
  have no := openHit (e:=e) (a.right c) (by
    intro k Λ g j z act eq
    exact body (comp i j) (g 0) z (pad (carryValid j (l.left t)) (by decide))
      (pad (carryEdge j (l.right t)) (by decide)) act eq)
  exact pad (h.exE (q:=.bot) no (cheap (foundDepth w p x y) (by decide))
    (by change 24 + 64 ≤ K; decide)) (by omega)

theorem witness (h : Pf Γ (memAt w p x y) d) (v : Pf Γ (valid w q) e)
    (l : Pf Γ (edge w q p) e) {k : Nat}
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ u z, Pf Δ (valid (w.map f) u) 512 →
        Pf Δ (edge (w.map f) u (f q)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) u z (f y)) 512 →
        Pf Δ (eqAt (w.map f) u (f x) z) 512 → Pf Δ .bot k) :
    Pf Γ .bot (max (max d e) k + 160) := by
  have l' := v.andI l (cap (linkDepth w q p) (by decide))
  exact pad (openFound (useMem h l') body) (by omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
