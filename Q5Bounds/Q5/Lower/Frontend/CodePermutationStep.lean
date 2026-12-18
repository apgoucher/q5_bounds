import Q5Bounds.Q5.Lower.Frontend.CodePermutationRead
import Q5Bounds.Q5.Lower.Frontend.CodePermutationLayer

/-! # Uniqueness by matching each member twice -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

/-- Uniqueness at one member, before or after opening any witnesses. -/
def Determinate (Γ : List (HF.Formula n)) (t : Target) (G T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v w u, Pf Δ (layer 4 (f G) v) 1024 →
    Pf Δ (member t (f G) (f T) v w) 24 →
    Pf Δ (member t (f G) (f T) v u) 24 → Pf Δ (.eq w u) (2^203)

theorem Determinate.map (h : Determinate Γ t G T) (j : Force.extend f Γ Δ) :
    Determinate Δ t (f G) (f T) := fun k => h (comp j k)

private theorem smallHit (t : Target) (G T v w u y : Fin n) :
    depth (andF (.mem u y) (member t G T v w)) ≤ 5000 ∧
      price (andF (.mem u y) (member t G T v w)) ≤ K := by
  have := depMember t G T v w
  simp only [price,K,depth_and,depth]; omega

private theorem send (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x z) 13248)
    (l : Pf Γ (layer 4 G v) 1024) (r : Pf Γ (member t G T v w) 24)
    (m : Pf Γ (.mem v x) 24) : Pf Γ (.mem w z) (2^203 + 100) := by
  have a := forward c (pad m (by decide))
  apply pad (openAt (Q:=.mem w z) a (smallHit ..).1 (of_decide_eq_true rfl)
    (e:=2^203+50) ?_) (by decide)
  intro Θ i pair
  have ar := carry i r
  have al := carry i l
  rw [renMember] at ar
  rw [renLayer] at al
  have eq := u i v.succ w.succ 0 al ar
    (pair.right (smallHit ..).2)
  have e := E.map i
  exact pad (ap (e.mem (e.symm eq) (e.refl z.succ))
    (pair.left (smallHit ..).2)) (by decide)

private theorem across (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x y) 13248) (c' : Pf Γ (covers t G T x z) 13248)
    (old : Pf Γ (before 4 G x) 0) (m : Pf Γ (.mem w y) 512) :
    Pf Γ (.mem w z) (2^203+160) := by
  have a := backward c m
  apply pad (openAt (Q:=.mem w z) a (smallHit ..).1 (of_decide_eq_true rfl)
    (e:=2^203+100) ?_) (by decide)
  intro Θ i pair
  have o := carry i old
  have r := carry i c'
  rw [renBefore] at o
  rw [renCovers] at r
  have f := pair.left (smallHit ..).2
  have l := descend (by decide) o f
  exact send (E.map i) (u.map i) r (pad l (by decide))
    (pair.right (smallHit ..).2) f

private theorem inclusion (E : EqEnv Γ) (u : Determinate Γ t G T)
    (c : Pf Γ (covers t G T x y) 13248) (c' : Pf Γ (covers t G T x z) 13248)
    (old : Pf Γ (before 4 G x) 0) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 z.succ)) (2^203+162) := by
  have i := Order.added (.mem 0 y.succ) Γ
  have o := carry i old
  have r := carry i c
  have s := carry i c'
  rw [renBefore] at o
  rw [renCovers] at r s
  have a := across (E.map i) (u.map i) r s o (w:=0) (get List.mem_cons_self)
  exact a.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem uniqueStep (E : EqEnv Γ) (ext : Ext Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Determinate Γ t G T) : UniqueStep Γ G := by
  intro m Δ f i x y z old l r
  have a := carryGraph i h
  have e := E.map i
  have v : Determinate Δ t (f G) (f T) := u.map i
  have c := readCovers e a l
  have b := readCovers e a r
  have p := (inclusion e v c b old).andI (inclusion e v b c old) (of_decide_eq_true rfl)
  have ax : Deriv Δ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp (ext.map i)
  exact (((ax.allE y).allE z).mp (Deriv.allI (Δ:=Δ) p)).enlarge
    (of_decide_eq_true rfl) (by decide)

/-- No assumption about totality or the levels of the outputs occurs
in the step. The remaining local test is determinacy of the action on
a single member, given uniqueness down the four membership paths. -/
theorem functionalIf (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ)
    (h : Pf Γ (graph t G M T) 0) (u : Determinate Γ t G T) :
    Pf Γ (functional G) (2^205) :=
  closeUnique (uniqueStep E ext h u) law
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
