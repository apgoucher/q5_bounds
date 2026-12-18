import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodeActive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

/-! # Entries and activations of the bounded Union name

Decode the observations at the actual ordered-pair row in the name,
aligning its two coordinates with those supplied by Separation.
Recover the two activations at the original condition under a single
existential before opening it in the caller's context. -/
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

namespace Rows

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem cleanAt (h : Rows Γ w u A Z) (E : Order.EqEnv Γ)
    (o : Pf Γ (op z c r) 24) (l : Pf Γ (.mem r Z) 24) :
    Pf Γ (Decide.Family.entryClauses w.carrier w.names z c) 5120 := by
  refine h.useRow (d:=4096) l (of_decide_eq_true rfl) ?_
  intro m Δ f i x y s v k tag a b _ _
  exact Read.clean (w:=w.map f) (z:=f z) (c:=f c)
    (E.map i) k (carry i o) tag a b

theorem live (h : Rows Γ w u A Z) (eqs : Order.EqEnv Γ) : Live.Rows Γ w Z := by
  intro m Δ f i x y e
  have g := Hit.mk e ((Decide.Graph.entDepth ..).trans (by decide))
  have j := comp i (opening g)
  have q := (h.map j).cleanAt (r:=0) (z:=x.succ) (c:=y.succ) (eqs.map j)
    g.opened.left.pf g.opened.right.pf
  exact pad (g.elim (p:=Decide.Family.entryClauses (f w.carrier) (f w.names) x y)
    (e:=5120) (done q) (of_decide_eq_true rfl)) (by decide)

private theorem decode (h : Rows Γ w u A Z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (m : Pf Γ (Filter.mark w t c) 24)
    (o : Pf Γ (op z c r) 24) (l : Pf Γ (.mem r Z) 24) :
    Pf Γ (Read.chain w t z u) (2^240+1088) := by
  have s₀ : price (Read.chain w t z u)+64 ≤ K := by
    have := Read.chainSize w t z u
    unfold price K; omega
  refine h.useRow (Q:=Read.chain w t z u) (d:=2^240+64) l s₀ ?_
  intro k Δ f i x y s v ord tag a _ left right
  rw [Read.chainMap]
  have k' : Pf Δ (Filter.mark (w.map f) (f t) (f c)) 24 := carry i m
  have o' : Pf Δ (op (f z) (f c) (f r)) 24 := carry i o
  exact Read.descend (r:=f r) (u:=f u) (v:=v) (x:=x) (y:=y) (z:=f z) (c:=f c)
    (s:=s) (t:=f t) (w:=w.map f) (E.map i) (O.map i) (Force.carryValid i vt)
    k' ord o' tag a left right

theorem path (h : Rows Γ w u A Z) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vt : Pf Γ (Force.valid w t) 512) (a : Pf Γ (Atoms.EqLogic.active w t z Z) 512) :
    Pf Γ (Read.chain w t z u) (2^240+1184) := by
  have b := Hit.mk a (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have j := b.opened.left
  have k := comp (opening b) (opening j)
  have r := (h.map k).decode (c:=(0 : Fin (n+1)).succ) (z:=z.succ.succ) (r:=0)
    (E.map k) (O.map k) (Force.carryValid k vt) (carry (opening j) b.opened.right.pf)
    j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=Read.chain (w.map Fin.succ) t.succ z.succ u.succ)
    (e:=2^240+1088) (by rw [Read.chainMap]; exact done r) ((Read.chainSize ..).trans (by decide))
  refine b.elim (p:=Read.chain w t z u) (e:=2^240+1136) ?_
    ((Read.chainSize ..).trans (by decide))
  rw [Read.chainMap]
  exact done s

theorem expand (h : Rows Γ w u A Z) (eqs : Order.EqEnv Γ) (o : Force.Preorder Γ w) :
    Expand Γ w u Z := by
  intro m Δ f i t a vt ac d body
  have e := (h.map i).path (eqs.map i) (o.map i) vt ac
  have g := Hit.mk e ((Read.chainSize ..).trans (by decide))
  have l := body (opening g) 0 (pad g.opened.left.pf (by decide))
    (pad g.opened.right.pf (by decide))
  exact pad (g.elim (p:=.bot) (e:=d) (done l) (of_decide_eq_true rfl)) (by omega)

end Rows
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end

