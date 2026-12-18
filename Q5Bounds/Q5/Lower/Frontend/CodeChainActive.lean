import Q5Bounds.Q5.Lower.Frontend.CodeChainBefore
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # Opening the chain z ∈ a ∈ b ∈ x for an active child z of x -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open Atoms.EqLogic (activeDepth)
open Atoms.Mem (cap cheap)
open SetProof.Order (EqEnv)
open private SetProof.Order.support SetProof.Order.witnesses SetProof.Order.partsOf from Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

variable {v : HF.Formula n}

def Path (Γ : List (HF.Formula n)) (z x : Fin n) (v : HF.Formula n) (e : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a b, Pf Δ (.mem (f z) a) 80 → Pf Δ (.mem a b) 80 → Pf Δ (.mem b (f x)) 80 →
      Pf Δ (rename f v) e

theorem Path.map (a : Path Γ z x v e) (i : Force.extend f Γ Δ) :
    Path Δ (f z) (f x) (rename f v) e := by
  intro m Λ g j u b zu ub bx
  rw [Line.rename_comp]
  exact a (comp i j) u b zu ub bx

private theorem fromOrdered (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (o : Pf Γ (ordered z y t) 24) (m : Pf Γ (.mem t x) 24) :
    Pf Γ v (e+99) := by
  let j := Prepared.shiftSlots n 2
  let Δ := SetProof.Order.witnesses z y t :: Γ.map (rename j)
  have i : Force.extend j Γ Δ := fun _ g => .tail _ (List.mem_map_of_mem g)
  have parts : Order.Parts Δ (j z) (j y) (j t) 1 0 :=
    SetProof.Order.partsOf List.mem_cons_self
  have h := eqs.map i
  have g : Pf Δ (.mem (j t) (j x)) 80 := pad (carry i m) (by decide)
  have body := c i 1 (j t) (h.leftMem parts.singleton) (h.leftMem parts.outer) g
  exact pad (Prepared.openBlock (n:=n) (m:=2) (v:=v) (e:=e) (u:=SetProof.Order.witnesses z y t)
    o body (of_decide_eq_true rfl) k) (by omega)

private theorem fromEntry (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (b : Pf Γ (entry x z y) 24) :
    Pf Γ v (e+147) := by
  let pair := andF (ordered z.succ y.succ 0) (.mem 0 x.succ)
  let Δ := pair :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have h : Pf Δ pair 0 := get List.mem_cons_self
  have k' : price (rename Fin.succ v) + 64 ≤ K := by rwa [price,depth_rename]
  have o := fromOrdered (eqs.map i) k' (Path.map c i)
    (h.left (of_decide_eq_true rfl)) (h.right (of_decide_eq_true rfl))
  exact pad (b.exE (q:=v) o (of_decide_eq_true rfl) k) (by omega)

private theorem openTag {l : HF.Formula (n+1)} (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (h : Pf Γ (ex (andF (entry x.succ z.succ 0) l)) 0)
    (dep : depth (ex (andF (entry x.succ z.succ 0) l)) ≤ 100) : Pf Γ v (e+195) := by
  let pair := andF (entry x.succ z.succ 0) l
  let Δ := pair :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have b : Pf Δ pair 0 := get List.mem_cons_self
  have d : depth pair ≤ 100 := by rw [depth_ex] at dep; exact Nat.le_trans (Nat.le_add_right _ 3) dep
  have k' : price (rename Fin.succ v) + 64 ≤ K := by rwa [price,depth_rename]
  have a := fromEntry (eqs.map i) k' (Path.map c i) (b.left (cap d (by decide)))
  exact pad (h.exE (q:=v) a (cheap dep (by decide)) k) (by omega)

theorem fromActive (eqs : EqEnv Γ) (k : price v + 64 ≤ K)
    (c : Path Γ z x v e) (h : Pf Γ (Atoms.EqLogic.active w p z x) 0) : Pf Γ v (e+195) := by
  have d := activeDepth w p z x
  unfold Atoms.EqLogic.active Q5Bounds.Choice.SetForcing.Certificate.activeF at h d
  exact openTag eqs k c h (d.trans (by decide))

theorem viaActive (eqs : EqEnv Γ) (a : depth u ≤ 2^250)
    (ih : Pf Γ (eval (beforeF (box (box u))) σ x) 0)
    (h : Pf Γ (Atoms.EqLogic.active w p z x) 0) : Pf Γ (eval u σ z) 355 := by
  refine fromActive (e:=160) eqs (by rw [price,evalDepth]; unfold K; omega) ?_ h
  intro m Δ f i a₁ b m₁ l g
  rw [mapEval]
  exact atThree a (carryEval i ih) m₁ l g

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
