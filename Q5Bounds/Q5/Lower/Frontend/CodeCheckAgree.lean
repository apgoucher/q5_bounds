import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows
import Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueBase
import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren

/-! # The membership induction step for uniqueness of checks

For a member t of y, open the graph witnessing y and use its first row
to read a child b and a checked value u with tag t. The second graph
supplies a value v of b all of whose tags belong to z. The only call
to Earlier compares u and v at this strict member b. The five existential
eliminations cost 240 on top of 2049 for the comparison and tag transfer.
Apply this argument in both directions under a fresh t, then specialize
Extensionality to y and z. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force Graph
open private Graph.reasonDepth Graph.valDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren

variable {n d e : Nat} {Γ : List (HF.Formula n)} {g a y z b u t : Fin n}

private theorem openPair {l r : HF.Formula (n+1)}
    (h : Pf Γ (ex (andF l r)) d) (size : depth (ex (andF l r)) ≤ 500)
    (body : let Δ := andF l r :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Pf Δ l 24 → Pf Δ r 24 → Pf Δ (.mem t.succ z.succ) e) :
    Pf Γ (.mem t z) (max d e + 48) := by
  have k : price (andF l r) ≤ K := by
    rw [depth_ex] at size
    unfold K price; omega
  have a : Pf (andF l r :: Γ.map (rename Fin.succ)) (andF l r) 0 := get List.mem_cons_self
  exact h.exE (body Atoms.Mem.bind (a.left k) (a.right k))
    (by unfold K price; omega) (of_decide_eq_true rfl)

private theorem fromSecondRow (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (good' : Pf Γ (good g) 24) (row : Pf Γ (entry g a z) 24)
    (child : Pf Γ (.mem b a) 512) (chk : Pf Γ (checkAt u b) 512)
    (tagged : Pf Γ (tag u t) 24) : Pf Γ (.mem t z) 2097 := by
  have pair := supplies (pad good' (by decide)) (pad row (by decide)) child
  have size : depth (ex (andF (entry g.succ b.succ 0) (contributes 0 z.succ))) ≤ 500 := by
    have e := entDepth g.succ b.succ 0
    have f := contributesDepth 0 z.succ
    rw [depth_ex,depth_and]
    omega
  apply openPair (e:=2049) pair size
  intro Δ i r c
  have g' := carry i good'
  rw [goodMap] at g'
  have eq := h i b.succ u.succ 0 (carry i child) (carryCheck i chk) (childCheck g' r)
  have t' := carry i tagged
  rw [tagMap] at t'
  exact actTag (pad c (by decide)) (moveTag (E.map i) eq t')

private theorem fromCheckedChild (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (child : Pf Γ (.mem b a) 512)
    (chk : Pf Γ (checkAt u b) 512) (tagged : Pf Γ (tag u t) 24) :
    Pf Γ (.mem t z) 2145 := by
  rw [checkEq] at v
  apply openPair (e:=2097) v ((checkDepth z a).trans (by decide))
  intro Δ i g' r
  have t' := carry i tagged
  rw [tagMap] at t'
  exact fromSecondRow (E.map i) (h.map i) g' r (carry i child) (carryCheck i chk) t'

private theorem fromValue (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (good' : Pf Γ (good g) 24)
    (child : Pf Γ (.mem b a) 24) (val : Pf Γ (value g b t) 24) :
    Pf Γ (.mem t z) 2193 := by
  apply openPair (e:=2145) val ((Graph.valDepth g b t).trans (by decide))
  intro Δ i r tagged
  have g' := carry i good'
  rw [goodMap] at g'
  exact fromCheckedChild (E.map i) (h.map i) (carryCheck i v)
    (pad (carry i child) (by decide)) (childCheck g' r) tagged

private theorem fromReason (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (v : Pf Γ (checkAt z a) 512) (good' : Pf Γ (good g) 24)
    (why : Pf Γ (reason g a t) 550) : Pf Γ (.mem t z) 2241 := by
  apply openPair (e:=2193) why ((Graph.reasonDepth g a t).trans (by decide))
  intro Δ i child val
  have g' := carry i good'
  rw [goodMap] at g'
  exact fromValue (E.map i) (h.map i) (carryCheck i v) g' child val

theorem inclusion (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem t y) 512) : Pf Γ (.mem t z) 2289 := by
  rw [checkEq] at u
  apply openPair (e:=2241) u ((checkDepth y a).trans (by decide))
  intro Δ i g' r
  exact fromReason (E.map i) (h.map i) (carryCheck i v) g'
    (justify (pad g' (by decide)) (pad r (by decide)) (carry i m))

private theorem inclusionAtFresh (E : Order.EqEnv Γ) (h : Earlier Γ a)
    (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 z.succ)) 2291 := by
  let Δ := HF.Formula.mem 0 y.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Atoms.Mem.bind
  have m : Pf Δ (.mem 0 y.succ) 512 := get List.mem_cons_self
  have l := inclusion (E.map i) (h.map i) (carryCheck i u) (carryCheck i v) m
  exact l.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem advance (E : Order.EqEnv Γ)
    (ext : Pf Γ (rename Fin.elim0 (PureZFCore.sentence .extensionality)) (2^240))
    (h : Earlier Γ a) (u : Pf Γ (checkAt y a) 512) (v : Pf Γ (checkAt z a) 512) :
    Pf Γ (.eq y z) (2^243) := by
  have l := inclusionAtFresh E h u v
  have r := inclusionAtFresh E h v u
  have both := l.andI r (of_decide_eq_true rfl)
  have same := (Deriv.allI (Δ:=Γ) both).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact pad (ap (extAt ext y z) same) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
