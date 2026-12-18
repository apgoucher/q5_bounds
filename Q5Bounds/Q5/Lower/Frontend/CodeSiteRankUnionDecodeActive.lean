import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodePair
import Q5Bounds.Q5.Lower.Frontend.CodeSetActive

/-! # Recovering both activations at the caller's condition
The same comparison t ≤ s is used twice. The path retains the common
middle witness and eliminates the tag and row parameters. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit done)
open Force (Pf K Site named valid get ap pad carry comp edge)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {r u z c s v A Z x y t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Read

private theorem moveChild (E : Order.EqEnv Γ)
    (h : Pf Γ (.eq x z) 600) (v : Pf Γ (Atoms.EqLogic.active w t x u) (2^240)) :
    Pf Γ (Atoms.EqLogic.active w t z u) (2^240+1) := by
  let P := Atoms.EqLogic.active (w.map Fin.succ) t.succ 0 u.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases z id
  have small : depth P ≤ 86 := Atoms.EqLogic.activeDepth ..
  have comp : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 :=
    Fin.cases h fun j => pad (E.refl j) (by decide)
  have r : Pf Γ ((Atoms.EqLogic.active w t x u).imp (Atoms.EqLogic.active w t z u)) (600+69+12*depth P) :=
    E.substitute P (small.trans (by decide)) ρ σ comp
  exact pad (ap r v) (by omega)

def chain (w : Site n) (t z u : Fin n) : HF.Formula n :=
  ex (andF (Atoms.EqLogic.active (w.map Fin.succ) t.succ 0 u.succ)
    (Atoms.EqLogic.active (w.map Fin.succ) t.succ z.succ 0))

theorem chainSize (w : Site n) (t z u : Fin n) : depth (chain w t z u) ≤ 120 := by
  have l := Atoms.EqLogic.activeDepth (w.map Fin.succ) t.succ 0 u.succ
  have r := Atoms.EqLogic.activeDepth (w.map Fin.succ) t.succ z.succ 0
  rw [chain,depth_ex,depth_and]
  omega

theorem chainMap (g : Fin n → Fin m) (w : Site n) (t z u : Fin n) :
    rename g (chain w t z u) = chain (w.map g) (g t) (g z) (g u) := rfl

private theorem down (O : Force.Preorder Γ w) (vt : Pf Γ (Force.valid w t) 512)
    (a : Pf Γ (Force.valid w s) 24) (l : Pf Γ (edge w t s) 4096)
    (p : Pf Γ (Atoms.EqLogic.active w s x v) 24) :
    Pf Γ (Atoms.EqLogic.active w t x v) (2^240) := by
  unfold Atoms.EqLogic.active at p ⊢
  exact Force.active_down (q:=s) (r:=t) (x:=x) (y:=v) O (pad a (by decide)) vt
    (pad l (by decide)) (pad p (by decide))

private theorem packed (b : Pf Γ (Atoms.EqLogic.active w t v u) (2^240))
    (l : Pf Γ (Atoms.EqLogic.active w t z v) (2^240+1)) :
    Pf Γ (chain w t z u) (2^240+64) := by
  have cap := chainSize w t z u
  have q := b.andI l (by
    have m := Atoms.EqLogic.activeDepth w t v u
    have n := Atoms.EqLogic.activeDepth w t z v
    rw [price,depth_and]
    unfold K; omega)
  refine pad (d:=2^240+37) ?_ (by decide)
  have d : price (chain w t z u) ≤ K := by unfold price K; omega
  unfold chain
  exact Deriv.exI v q d

theorem descend (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t c) 24)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24)
    (h : Pf Γ (doubleton s s y) 24) (a : Pf Γ (Force.valid w s) 24)
    (left : Pf Γ (Atoms.EqLogic.active w s v u) 24) (right : Pf Γ (Atoms.EqLogic.active w s x v) 24) :
    Pf Γ (chain w t z u) (2^240+64) := by
  obtain ⟨i,j⟩ := matchRow E k o
  have l := below E m h j
  exact packed (down O vt a l left) (moveChild E i (down O vt a l right))

end Read
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end

