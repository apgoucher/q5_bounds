import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceCycle

/-! # A bounded test for the first coordinate

The members of the code {{i},{i,a}} all contain v precisely when v = i.
This also handles the degenerate case i = a. The proofs open the pair
code twice and test the singleton when excluding the key.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open private AddSeed.scope AddSeed.scopeEnv AddSeed.openOrdered AddSeed.partsOf
  from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare

def key (v q : Fin n) : HF.Formula n := .all (.imp (.mem 0 q.succ) (.mem v.succ 0))

theorem keyDepth (v q : Fin n) : depth (key v q) = 2 := rfl

theorem leftMem (e : Env Γ) (u : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have a : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (u.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let no := neg (HF.Formula.eq x x)
  have m : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := ap m ((e.push _).refl x)
  have l : Pf Γ (orF (.eq x x) (.eq x y)) 15 :=
    (extra (neg (.eq x y)) t).impI.classical.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (a.right (of_decide_eq_true rfl)) l) (by decide)

private theorem toPart (e : Env Γ) (m : Pf Γ (.mem i s) 80) (u : Pf Γ (.eq v i) 8)
    (r : Fin n) : Pf (.eq r s :: Γ) (.mem v r) 81 := by
  have k := e.push (.eq r s)
  have b : Pf (.eq r s :: Γ) (.eq r s) 0 := get List.mem_cons_self
  exact ap (k.mem (k.symm (extra _ u)) (k.symm b)) (extra _ m)

private theorem atPart (e : Env Γ) (d : Parts Γ i a q s t) (u : Pf Γ (.eq v i) 8)
    (m : Pf Γ (.mem r q) 0) : Pf Γ (.mem v r) 105 :=
  orCases (doubletonOut d.outer m) (toPart e (leftMem e d.singleton) u r)
    (toPart e (leftMem e d.both) u r)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem keyAt (e : Env Γ) (d : Parts Γ i a q s t) (u : Pf Γ (.eq v i) 8) :
    Pf Γ (key v q) 111 := by
  let m := HF.Formula.mem 0 q.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  have b : Parts Δ i.succ a.succ q.succ s.succ t.succ :=
    ⟨AddSeed.raise m d.singleton, AddSeed.raise m d.both, AddSeed.raise m d.outer⟩
  have l := atPart (r:=0) (v:=v.succ) (e.next m) b (AddSeed.raise m u) (get List.mem_cons_self)
  exact l.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem notKeyAt (e : Env Γ) (d : Parts Γ i a q s t)
    (u : Pf Γ (neg (.eq v i)) 8) : Pf Γ (neg (key v q)) 109 := by
  have k : Pf (key v q :: Γ) (key v q) 0 := get List.mem_cons_self
  have h : Pf (key v q :: Γ) (.imp (.mem s q) (.mem v s)) 2 :=
    (k.allE s).enlarge (of_decide_eq_true rfl) le_rfl
  have m := ap h (extra _ (leftMem e d.outer))
  have bad := ap (extra _ u) (singletonOut (extra _ d.singleton) m)
  exact bad.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem keyOf (e : Env Γ) (d : Pf Γ (ordered i a q) 24) (u : Pf Γ (.eq v i) 8) :
    Pf Γ (key v q) 220 := by
  have z : Parts (AddSeed.scope Γ i a q) i.succ.succ a.succ.succ q.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have w : Pf (AddSeed.scope Γ i a q) (.eq v.succ.succ i.succ.succ) 8 :=
    AddSeed.raise _ (AddSeed.raise _ u)
  exact pad (AddSeed.openOrdered (p:=key v q) (d:=111) d
    (keyAt (AddSeed.scopeEnv e i a q) z w) (of_decide_eq_true rfl) (by decide)) (by decide)

theorem notKeyOf (e : Env Γ) (d : Pf Γ (ordered i a q) 24) (u : Pf Γ (neg (.eq v i)) 8) :
    Pf Γ (neg (key v q)) 220 := by
  have z : Parts (AddSeed.scope Γ i a q) i.succ.succ a.succ.succ q.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have w : Pf (AddSeed.scope Γ i a q) (neg (.eq v.succ.succ i.succ.succ)) 8 :=
    AddSeed.raise _ (AddSeed.raise _ u)
  exact pad (AddSeed.openOrdered (p:=neg (key v q)) (d:=109) d
    (notKeyAt (AddSeed.scopeEnv e i a q) z w) (of_decide_eq_true rfl) (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Patch
end
