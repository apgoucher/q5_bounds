import Q5Bounds.Q5.Lower.Frontend.CodeSearchComparison
import Q5Bounds.Q5.Lower.Frontend.CodeChainInput

/-! # No cycles at a single condition

Induct on the right endpoint x. Pass to a lower condition with an active
child z of x equal to the left endpoint y. Transport both memberships
from y to z. The induction at z applies even when z is not a live name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Foundation Foundation.AtomicInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic (memAt eqAt renMem keep)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

open private Foundation.membership from Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

def pair (w : Site n) (p x y : Fin n) :=
  (Force.valid w p).imp ((memAt w p y x).imp ((memAt w p x y).imp .bot))

theorem pairDepth (w : Site n) (p x y : Fin n) : depth (pair w p x y) ≤ 89 := by
  have h : depth (memAt w p y x) ≤ 86 := Atoms.Mem.memDepth ..
  have k : depth (memAt w p x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [pair,depth,Force.valid]
  omega

theorem renPair (f : Fin n → Fin m) :
    rename f (pair w p x y) = pair (w.map f) (f p) (f x) (f y) := by
  simp only [pair,rename,renMem]
  rfl

def allPairs (w : Site n) (x : Fin n) :=
  HF.Formula.all (.all (pair ((w.map Fin.succ).map Fin.succ) 1 x.succ.succ 0))

def predicate : Predicate where
  test := allPairs
  move f w x := by rw [allPairs,rename,rename,renPair]; rfl
  small w x := by
    have h := pairDepth ((w.map Fin.succ).map Fin.succ) 1 x.succ.succ 0
    simp only [allPairs,depth]
    omega

theorem specialize (h : Pf Γ (predicate.test w x) d) (p y : Fin n) :
    Pf Γ (pair w p x y) (d+4) := by
  have a := (h.allE p).enlarge
    (max_le le_rfl (Atoms.Mem.cap (predicate.small w x) (by decide))) le_rfl
  rw [rename,renPair] at a
  have b := pairDepth (w.map Fin.succ) p.succ x.succ 0
  have c := (a.allE y).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ b) (by decide))) le_rfl
  rw [renPair] at c
  exact c

theorem descend (a : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) 512) (m : Pf Γ (memAt w p x y) 512) :
    Pf Γ (memAt w q x y) (T+4) :=
  pad (ap (ap (ap (ap ((Force.Laws.here a.order).down (.mem 0 1) p q (two x y)) vp) vq) l) m) (by decide)

theorem useChild (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (v : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p z x) 512) (eq : Pf Γ (eqAt w p y z) 512)
    (l : Pf Γ (memAt w p y x) (T+4)) (r : Pf Γ (memAt w p x y) (T+4)) :
    Pf Γ .bot (2^248+10) := by
  have refl := ap (a.here.refl p x) v
  have h := Foundation.membership a (pad v (by decide)) y z x x
  have k := Foundation.membership a (pad v (by decide)) x x y z
  have zx := ap (ap (ap h eq) refl) l
  have xz := ap (ap (ap k refl) eq) r
  have no := specialize (atChild ih act) p x
  exact pad (ap (ap (ap no v) xz) zx) (by decide)

theorem contradiction (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (memAt w p y x) 512) (r : Pf Γ (memAt w p x y) 512) :
    Pf Γ .bot (2^248+170) := by
  have self := Force.self a.order (pad v (by decide))
  apply pad (witness (k:=2^248+10) l (pad v (by decide)) self ?_) (by decide)
  intro m Δ f i q z vq le act eq
  have b := a.map i
  exact useChild b (carryIH i ih) vq act eq
    (descend b (carryValid i v) vq le (carryMem i l))
    (descend b (carryValid i v) vq le (carryMem i r))

theorem atPair (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512)
    (p y : Fin n) : Pf Γ (pair w p x y) (2^248+176) := by
  let Δ := memAt w p x y :: memAt w p y x :: Force.valid w p :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have h := contradiction (p:=p) (y:=y) (x:=x) (a.map i) (carryIH i ih)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have d := pairDepth w p x y
  apply h.impI.impI.impI.enlarge _ le_rfl
  simp only [pair,depth,price,K] at d ⊢
  omega

theorem step (a : Foundation.Data Γ w) (ih : Pf Γ (childIH predicate w x) 512) :
    Pf Γ (predicate.test w x) (2^248+184) := by
  let Δ := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ u => List.mem_map_of_mem u
  have j : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) := fun _ u => List.mem_map_of_mem u
  have k := Force.comp i j
  have h := atPair (a.map k) (carryIH k ih) 1 0
  have b := pairDepth (w.map (Fin.succ ∘ Fin.succ)) 1 x.succ.succ 0
  apply h.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,Function.comp_def] at b ⊢
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
end
