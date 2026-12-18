import Q5Bounds.Q5.Lower.Frontend.CodeSetBase
import Q5Bounds.Q5.Lower.Frontend.CodeSetMemTest

/-! # Moving a membership witness through the order -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Mem
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open Atomic (five)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf Site valid edge tr N K get pad ap extend carry carryValid carryEdge carryTr)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q s x y : Fin n}

theorem bind {a : HF.Formula (n+1)} :
    Force.extend Fin.succ Γ (a :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem compose (o : Force.Preorder Γ w)
    (v : Pf Γ (valid w p) d) (a : Pf Γ (link w s q) d) (b : Pf Γ (link w q p) d)
    (ok : V ≤ d) : Pf Γ (link w s p) (d+60) := by
  have sa := cap (linkDepth w s q) (by decide)
  have sb := cap (linkDepth w q p) (by decide)
  have sc := cap (linkDepth w s p) (by decide)
  have f := pad (o.trans p q s) ok
  have h := ap (ap (ap (ap (ap f v) (b.left sb)) (a.left sa)) (a.right sa)) (b.right sb)
  exact pad ((a.left sa).andI h sc) (by omega)

theorem downward (o : Force.Preorder Γ w) (v : Pf Γ (valid w p) V)
    (l : Pf Γ (link w q p) V) (h : Pf Γ (mem w p x y) V) :
    Pf Γ (mem w q x y) (V+80) := by
  have ι := bind (Γ:=Γ) (a:=link (w.map Fin.succ) 0 q.succ)
  have b := carry ι l
  rw [moveLink] at b
  have t := compose (o.map ι) (carryValid ι v) (get List.mem_cons_self) b le_rfl
  have m : Pf _ (mem (w.map Fin.succ) p.succ x.succ y.succ) V := carryTr ι h
  exact pad (introMem (useMem m t)) (by omega)

theorem relax (o : Force.Preorder Γ w) (v : Pf Γ (valid w p) d)
    (l : Pf Γ (link w q p) d) (h : Pf Γ (found w q x y) d) (ok : V ≤ d) :
    Pf Γ (found w p x y) (d+200) := by
  have ι := bind (Γ:=Γ) (a:=sample w q x y)
  have b := carry ι l
  rw [moveLink] at b
  have sampleAt : Pf (sample w q x y :: Γ.map (rename Fin.succ)) (sample w q x y) d :=
    get List.mem_cons_self
  have u := cap (sampleDepth w q x y) (by decide)
  have right := sampleAt.right u
  have t := compose (o.map ι) (pad (carryValid ι v) (Nat.le_add_right d 24))
    (sampleAt.left u) (pad b (Nat.le_add_right d 24)) (by omega)
  have pair := t.andI right (cap (sampleDepth w p x y) (by decide))
  have fresh := pair.exFresh (cap (foundDepth w p x y) (by decide))
  exact pad (h.exE (q:=found w p x y) fresh (cheap (foundDepth w q x y) (by decide))
    (cheap (foundDepth w p x y) (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
