import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSubst

/-! # One step in an addition graph

Open the old value, next index and new value in that order. Only the
two entry tests need to be transferred to the new graph. Prefixing the
new final step uses the same introduction rule.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def node (g i a j b : Fin n) : HF.Formula n :=
  andF (entry g i a) (andF (successor i j)
    (andF (successor a b) (entry g j b)))

def value (g i a j : Fin n) := ex (node g.succ i.succ a.succ j.succ 0)
def index (g i a : Fin n) := ex (value g.succ i.succ a.succ 0)
def one (g i : Fin n) := ex (index g.succ i.succ 0)
def steps (g y : Fin n) : HF.Formula n := .all (.imp (.mem 0 y.succ) (one g.succ 0))

theorem succDepth (i j : Fin n) : depth (successor i j) = 7 := rfl

theorem nodeDepth (g i a j b : Fin n) : depth (node g i a j b) = 33 := by
  simp only [node,depth_and,entryDepth,succDepth]
  rfl

theorem valueDepth (g i a j : Fin n) : depth (value g i a j) = 36 := by
  rw [value, depth_ex, nodeDepth]

theorem indexDepth (g i a : Fin n) : depth (index g i a) = 39 := by
  rw [index, depth_ex, valueDepth]

theorem oneDepth (g i : Fin n) : depth (one g i) = 42 := by
  rw [one, depth_ex, indexDepth]

theorem stepsDepth (g y : Fin n) : depth (steps g y) = 44 := by
  simp only [steps, depth, oneDepth]
  rfl

private theorem assemble (l : Pf Γ (entry h i a) 522)
    (s : Pf Γ (successor i j) 256) (t : Pf Γ (successor a b) 256)
    (r : Pf Γ (entry h j b) 522) : Pf Γ (node h i a j b) 594 := by
  have q := t.andI r (by rw [price, depth_and, succDepth, entryDepth]; decide)
  have k := s.andI q (by simp only [price, depth_and, succDepth, entryDepth]; decide)
  exact l.andI k (by change price (node h i a j b) ≤ K; rw [price,nodeDepth]; decide)

theorem oneStep (l : Pf Γ (entry h i a) 522)
    (s : Pf Γ (successor i j) 256) (t : Pf Γ (successor a b) 256)
    (r : Pf Γ (entry h j b) 522) : Pf Γ (one h i) 630 := by
  have v : Pf Γ (value h i a j) 606 :=
    Deriv.exI b (assemble l s t r) (by rw [price,depth_ex,nodeDepth]; decide)
  have u : Pf Γ (index h i a) 618 :=
    Deriv.exI j v (by rw [price,depth_ex,valueDepth]; decide)
  exact Deriv.exI a u (by rw [price,depth_ex,indexDepth]; decide)

private theorem Keep.replay (k : Keep Γ g h y v)
    (t : Pf Γ (.mem i y) 0) (u : Pf Γ (node g i a j b) 0) :
    Pf Γ (one h i) 630 := by
  have z : price (node g i a j b) ≤ K := by rw [price,nodeDepth]; decide
  have l := u.left z
  have m := u.right z
  have km : price (andF (successor i j) (andF (successor a b) (entry g j b))) ≤ K :=
    by simp only [price,depth_and,succDepth,entryDepth]; decide
  have s := pad (m.left km) (show 48 ≤ 256 by decide)
  have r := m.right km
  have kr : price (andF (successor a b) (entry g j b)) ≤ K :=
    by rw [price,depth_and,succDepth,entryDepth]; decide
  exact oneStep (k.copy (pad (k.asymm t) (by decide)) (pad l (by decide))) s
    (pad (r.left kr) (by decide)) (k.copy (k.before t s) (pad (r.right kr) (by decide)))

theorem Keep.old (k : Keep Γ g h y v)
    (t : Pf Γ (.mem i y) 0) (u : Pf Γ (one g i) 128) :
    Pf Γ (one h i) 774 := by
  let p := index g.succ i.succ 0
  let q := value g.succ.succ i.succ.succ 1 0
  let r := node g.succ.succ.succ i.succ.succ.succ 2 1 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  let Ξ := r :: Θ.map (rename Fin.succ)
  have ep : Pf Δ p 0 := get List.mem_cons_self
  have eq : Pf Θ q 0 := get List.mem_cons_self
  have er : Pf Ξ r 0 := get List.mem_cons_self
  have et : Pf Ξ (.mem i.succ.succ.succ y.succ.succ.succ) 0 :=
    AddSeed.raise r (AddSeed.raise q (AddSeed.raise p t))
  have hit := (((k.next p).next q).next r).replay et er
  have z : Pf Θ (one h.succ.succ i.succ.succ) 678 :=
    Deriv.exE (p:=r) (q:=one h.succ.succ i.succ.succ) eq hit
      (by rw [price,depth_ex]; unfold r; rw [nodeDepth]; decide) (by rw [price,oneDepth]; decide)
  have a : Pf Δ (one h.succ i.succ) 726 :=
    Deriv.exE (p:=q) (q:=one h.succ i.succ) ep z
      (by rw [price,depth_ex]; unfold q; rw [valueDepth]; decide) (by rw [price,oneDepth]; decide)
  exact Deriv.exE (p:=p) (q:=one h i) u a
    (by rw [price,depth_ex]; unfold p; rw [indexDepth]; decide) (by rw [price,oneDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
