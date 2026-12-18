import Q5Bounds.Q5.Lower.Frontend.CodeSetMemOrder

/-! # Double negation elimination for forced membership

If no witness is available below a given stronger condition, then
every further extension refutes membership. Applying the forced
double negation at that condition gives a contradiction.
-/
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
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem plus {a : HF.Formula n} : Force.extend id Γ (a :: Γ) := by
  intro u i
  rw [renameId]
  exact .tail _ i

abbrev atom : HF.Formula 2 := .mem 0 1

theorem deny (o : Force.Preorder Γ w) (v : Pf Γ (valid w q) (V+24))
    (no : Pf Γ ((found w q x y).imp .bot) V) :
    Pf Γ (tr w q (two x y) (N atom)) (V+300) := by
  let Δ := Force.below Γ w q (two x y) atom
  let z := w.map Fin.succ
  have ι := Force.intoBelow Γ w q (two x y) atom
  have u : Pf Δ (valid z 0) V := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Δ (edge z 0 q.succ) V := get (.tail _ List.mem_cons_self)
  have m : Pf Δ (mem z 0 x.succ y.succ) V := get List.mem_cons_self
  have refl := ap ((o.map ι).refl 0) u
  have self := u.andI refl (cap (linkDepth z 0 0) (by decide))
  have witness := useMem m self
  have sub := u.andI l (cap (linkDepth z 0 q.succ) (by decide))
  have old := relax (o.map ι) (pad (carryValid ι v) (by omega : V+24 ≤ V+40))
    (pad sub (by omega)) (pad witness (by unfold V; omega)) (by omega)
  have bad := carry ι no
  rw [rename,moveFound,rename] at bad
  have clash := ap bad old
  exact pad (Force.impI (Γ:=Γ) (w:=w) (p:=q) (σ:=two x y) (a:=atom) (b:=.bot)
    (by decide) clash) (by omega)

theorem fromNN (o : Force.Preorder Γ w) (l : Pf Γ (link w q p) V)
    (h : Pf Γ (tr w p (two x y) (N (N atom))) V) :
    Pf Γ (found w q x y) (V+350) := by
  have ι := plus (Γ:=Γ) (a:=(found w q x y).imp .bot)
  have room := cap (linkDepth w q p) (by decide)
  have v := (l.left room)
  have e := (l.right room)
  have raised : Force.Preorder ((found w q x y).imp .bot :: Γ) w := o.map ι
  have no := deny (x:=x) (y:=y) raised
    (q:=q) (v.weaken (fun _ i => .tail _ i)) (get List.mem_cons_self)
  have clash := Force.mp (a:=N atom) (b:=.bot) (σ:=two x y) (w:=w) (p:=p) (q:=q)
    (by decide) (h.weaken (fun _ i => .tail _ i))
    (pad (v.weaken (fun _ i => .tail _ i)) (by omega))
    (pad (e.weaken (fun _ i => .tail _ i)) (by omega)) no
  have hd := foundDepth w q x y
  change Pf _ (.bot : HF.Formula n) _ at clash
  apply clash.impI.classical.enlarge
  · simp only [price,depth]
    unfold K
    omega
  · omega

theorem regular (o : Force.Preorder Γ w) (h : Pf Γ (tr w p (two x y) (N (N atom))) V) :
    Pf Γ (mem w p x y) (V+360) := by
  have ι := bind (Γ:=Γ) (a:=link (w.map Fin.succ) 0 p.succ)
  have k := carryTr ι h
  rw [SetArithmetic.two_map] at k
  exact pad (introMem (fromNN (o.map ι) (get List.mem_cons_self) k)) (by omega)

end Q5Bounds.Frontend.SetProof.Atoms.Mem
end
