import Q5Bounds.Q5.Lower.Frontend.CodeDecideRows
import Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder

/-! # The direct active-child law, obtained without a check uniqueness theorem -/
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

namespace Graph
variable {g b c u : Fin n}

private theorem openRow {l r : HF.Formula (n+1)}
    (a' : Pf Γ (ex (andF l r)) d) (k : price (ex (andF l r))+64 ≤ K)
    (body : let Δ := andF l r :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ l 512 → Pf Δ r 512 →
      Pf Δ (childAt y.succ a.succ) e) :
    Pf Γ (childAt y a) (max d e+48) := by
  have t : price (andF l r) ≤ K := by
    rw [price,depth_ex] at k
    unfold price; omega
  have h : Pf (andF l r :: Γ.map (rename Fin.succ)) (andF l r) 0 := get List.mem_cons_self
  apply a'.exE _ k (childPrice y a)
  rw [renChild]
  exact body Atoms.Mem.bind (pad (h.left t) (by decide)) (pad (h.right t) (by decide))

private theorem cost {v : HF.Formula n} (b : depth v ≤ 500) :
    price v + 64 ≤ K := by unfold K price; omega

private theorem tagDepth (u t : Fin n) : depth (tag u t) ≤ 100 := by
  have h := ordDepth u.succ 0 t.succ
  rw [tag,depth_ex,depth_and]
  have b : depth (empty (0 : Fin (n+1))) ≤ 10 := of_decide_eq_true rfl
  omega

private theorem valDepth (g b t : Fin n) : depth (value g b t) ≤ 150 := by
  have h := tagDepth 0 t.succ
  have e := entDepth g.succ b.succ 0
  rw [value,depth_ex,depth_and]
  omega

private theorem reasonDepth (g a t : Fin n) : depth (reason g a t) ≤ 200 := by
  have h := valDepth g.succ 0 t.succ
  rw [reason,depth_ex,depth_and,depth]
  omega

private theorem fromTag (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem b a) 512)
    (row : Pf Γ (entry g b u) 512) (v : Pf Γ (tag u t) 512) :
    Pf Γ (childAt y a) 1120 := by
  apply openRow (e:=1072) v (cost ((tagDepth u t).trans (by decide)))
  intro Δ i _ r
  have h' := carry i h
  have l' := carry i l
  have e' := carry i row
  rw [goodMap] at h'
  rw [orderedEq] at l'
  rw [entryEq] at e'
  exact childIntro h' (replace (eqs.map i) l' r e') (carry i m)

private theorem fromValue (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem b a) 512)
    (v : Pf Γ (value g b t) 512) :
    Pf Γ (childAt y a) 1168 := by
  apply openRow (e:=1120) v (cost ((valDepth g b t).trans (by decide)))
  intro Δ i row t'
  have h' := carry i h
  have l' := carry i l
  rw [goodMap] at h'
  rw [orderedEq] at l'
  exact fromTag (eqs.map i) h' l' (carry i m) row t'

private theorem fromReason (eqs : Order.EqEnv Γ) (h : Pf Γ (good g) 512)
    (l : Pf Γ (ordered y c t) 512) (r : Pf Γ (reason g a t) 550) :
    Pf Γ (childAt y a) 1216 := by
  apply openRow (e:=1168) r (cost ((reasonDepth g a t).trans (by decide)))
  intro Δ i mem v
  have h' := carry i h
  have l' := carry i l
  rw [goodMap] at h'
  rw [orderedEq] at l'
  exact fromValue (eqs.map i) h' l' mem v

private theorem fromPair (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (l : Pf Γ (ordered y c t) 512) (m : Pf Γ (.mem t z) 512) :
    Pf Γ (childAt y a) 1264 := by
  rw [checkEq] at h
  apply openRow (e:=1216) h (cost ((checkDepth z a).trans (by decide)))
  intro Δ i g r
  have l' := carry i l
  rw [orderedEq] at l'
  exact fromReason (eqs.map i) g l' (justify g r (carry i m))

private theorem fromEntry (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (e : Pf Γ (entry z y c) 512) : Pf Γ (childAt y a) 1312 := by
  apply openRow (e:=1264) e (cost ((entDepth z y c).trans (by decide)))
  intro Δ i l m
  exact fromPair (eqs.map i) (carryCheck i h) l m

theorem decode (eqs : Order.EqEnv Γ) (h : Pf Γ (checkAt z a) 512)
    (u : Pf Γ (child w p y z) 512) : Pf Γ (childAt y a) 1360 := by
  apply openRow (e:=1312) u (cost ((Atoms.EqLogic.activeDepth w p y z).trans (by decide)))
  intro Δ i row _
  exact fromEntry (eqs.map i) (carryCheck i h) row

end Graph

theorem children (eqs : Order.EqEnv Γ) (w : Site n) : Children Γ w := by
  intro m Δ f i p z a y _ chk act
  exact pad (Graph.decode (eqs.map i) chk act) (by decide)

variable {Ω : List (HF.Formula 1)}

theorem scopeEquality (h : Order.Equality Ω) : Order.EqEnv (scope Ω) := by
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend (Prepared.shiftSlots 16 2) (Atoms.context Ω) (scope Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  exact (((h.atBase 11).push Prepare.site).map i).map j

theorem decoder (eqs : Order.Equality Ω) (live : Live (scope Ω) site) :
    Decoder (scope Ω) site 0 :=
  decoderOf (children (scopeEquality eqs) site) live

end Q5Bounds.Frontend.SetProof.Decide
end
