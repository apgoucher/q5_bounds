import Q5Bounds.Q5.Lower.Frontend.CodeTermArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Ground assumptions for a one-entry arithmetic graph

The two slots of the seed hold x and an arbitrary empty z. Every inductive
set has an empty member u. Extensionality gives u = z and membership
congruence then gives z in the inductive set. Pairing will supply the
graph with the sole entry (z,x). These proofs keep the smaller rank bound
of the arithmetic calibration throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

abbrev K := cap
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

theorem get (h : p ∈ Γ) : Pf Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (a : Pf Γ p d) (h : d ≤ e) : Pf Γ p e := a.enlarge le_rfl h

theorem ap (f : Pf Γ (.imp p q) d) (a : Pf Γ p e) : Pf Γ q (max d e + 1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem extra (a : HF.Formula n) (b : Pf Γ p d) : Pf (a :: Γ) p d :=
  b.weaken fun _ h => .tail _ h

theorem raise (a : HF.Formula (n+1)) (b : Pf Γ p d) :
    Pf (a :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  extra _ (b.subst Fin.succ)

structure Env (Γ : List (HF.Formula n)) : Prop extends Order.EqEnv Γ where
  ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ
  pair : Order.pairLaw n ∈ Γ

theorem Env.push (a : Env Γ) (p : HF.Formula n) : Env (p :: Γ) :=
  ⟨a.toEqEnv.push p,.tail _ a.ext,.tail _ a.pair⟩

theorem Env.fresh (a : Env Γ) : Env (Γ.map (rename Fin.succ)) :=
  ⟨a.toEqEnv.fresh,List.mem_map_of_mem a.ext,List.mem_map_of_mem a.pair⟩

theorem Env.next (a : Env Γ) (p : HF.Formula (n+1)) :
    Env (p :: Γ.map (rename Fin.succ)) := a.fresh.push p

theorem Env.refl (a : Env Γ) (x : Fin n) : Pf Γ (.eq x x) 2 :=
  Order.AtRank.refl (by decide) a.toEqEnv x

theorem Env.symm (a : Env Γ) (t : Pf Γ (.eq x y) d) :
    Pf Γ (.eq y x) (d+5) :=
  Order.AtRank.symm (by decide) a.toEqEnv t

theorem Env.trans (a : Env Γ) (t : Pf Γ (.eq x y) d) (r : Pf Γ (.eq y z) e) :
    Pf Γ (.eq x z) (max d e+8) :=
  Order.AtRank.trans (by decide) a.toEqEnv t r

theorem Env.mem (a : Env Γ) (t : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (.imp (.mem x y) (.mem u v)) (max d e+10) :=
  Order.AtRank.mem (by decide) a.toEqEnv t r

/-- Empty antecedents provide any consequent under a membership test. -/
theorem vacuous {t : HF.Formula (n+1)} (h : Pf Γ (empty x) d)
    (room : depth t ≤ 512) : Pf Γ (.all (.imp (.mem 0 x.succ) t)) (d+19) := by
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have neg : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) .bot) (d+2) :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf Δ .bot (d+3) := ap (extra _ neg) (get (d:=0) List.mem_cons_self)
  apply (extra (t.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [price,depth,K,cap]
    omega
  · omega

theorem Env.emptyEq (a : Env Γ) (b : Pf Γ (empty x) 24) (c : Pf Γ (empty y) 24) :
    Pf Γ (.eq x y) 80 := by
  have h : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp a.ext
  have t := ((h.allE x).allE y)
  have l := vacuous (t:=.mem 0 y.succ) b (of_decide_eq_true rfl)
  have r := vacuous (t:=.mem 0 x.succ) c (of_decide_eq_true rfl)
  have lr := l.fresh.andI r.fresh (of_decide_eq_true rfl)
  exact (t.mp lr.allI).enlarge (of_decide_eq_true rfl) (by decide)

theorem Env.zero (a : Env Γ) (h : Pf Γ (empty x) 0) : Pf Γ (number x) 160 := by
  let I : HF.Formula (n+1) := LaverWA0.VonNeumannArithmetic.inductiveSet 0
  let Δ := I :: Γ.map (rename Fin.succ)
  let pair : HF.Formula (n+2) := andF (empty 0) (.mem 0 1)
  let Θ := pair :: Δ.map (rename Fin.succ)
  have w : Pf Δ I 0 := get List.mem_cons_self
  have choose : Pf Δ (ex pair) 24 := w.left (of_decide_eq_true rfl)
  have t : Pf Θ pair 0 := get List.mem_cons_self
  have e : Env Θ := (a.next I).next pair
  have z : Pf Θ (empty x.succ.succ) 24 := pad (raise pair (raise I h)) (by decide)
  have eq := e.emptyEq (t.left (of_decide_eq_true rfl)) z
  have hit := ap (e.mem eq (e.refl 1)) (t.right (of_decide_eq_true rfl))
  have out := choose.exE (q:=.mem x.succ 0) hit (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact out.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

/-! # The right coordinate of equal pair codes

The low-rank disjunction proofs specialize the arguments of CodeOrderDoubleton.
For pairs (x,y) and (x,z) with equal codes, {x,y} belongs to the second
code. Thus y = x or y = z. Swapping gives z = x or z = y, so y = z.
The codes themselves may be distinct slots in the proof context.
-/

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pf Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,K,cap]
    omega
  · omega

private theorem orRight (t : Pf Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,K,cap]
    omega
  · omega

theorem orCases (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,cap]
    omega
  · omega

theorem Env.rightMem (a : Env Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem y z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pf Γ (doubleton x y z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pf Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pf Γ (doubleton x x z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (get (d:=0) List.mem_cons_self)
    (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Env.move (a : Env Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z x) 80) :
    Pf Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pf Γ (doubleton x x s) 48
  both : Pf Γ (doubleton x y b) 48
  outer : Pf Γ (doubleton s b w) 48

variable {s b t c : Fin n}

private theorem Parts.alternatives (a : Parts Γ x y w s b) (j : Parts Γ x z u t c)
    (h : Env Γ) (same : Pf Γ (.eq w u) 128) : Pf Γ (orF (.eq y x) (.eq y z)) 180 := by
  have hit := ap (h.mem (h.refl b) same) (h.rightMem a.outer)
  have bw := doubletonOut j.outer hit
  have yb := h.rightMem a.both
  have y₁ : Pf (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have y₂ : Pf (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y z) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.right (a : Parts Γ x y w s b) (j : Parts Γ x z u t c)
    (h : Env Γ) (same : Pf Γ (.eq w u) 120) : Pf Γ (.eq y z) 240 := by
  have yz := a.alternatives j h (pad same (by decide))
  have zy := j.alternatives a h (pad (h.symm same) (by decide))
  let Δ := HF.Formula.eq y x :: Γ
  have x₁ : Pf (.eq z x :: Δ) (.eq y z) 13 :=
    (h.push _ |>.push _).trans (get (d:=0) (.tail _ List.mem_cons_self))
      ((h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq z y :: Δ) (.eq y z) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ zy) x₁ x₂ (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yz r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
