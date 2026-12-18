import Q5Bounds.Q5.Lower.Frontend.CodeOrderEquality
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrder

/-! # Equality in any renamed set context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

def closed (n : Nat) (a : HF.Formula 0) : HF.Formula n := rename Fin.elim0 a

structure EqEnv (Γ : List (HF.Formula n)) : Prop where
  r : closed n eqRefl ∈ Γ
  s : closed n eqSymm ∈ Γ
  t : closed n eqTrans ∈ Γ
  m : closed n eqMem ∈ Γ

theorem Equality.atBase (a : Equality Ω) (k : Nat) : EqEnv (base k Ω) :=
  ⟨List.mem_map_of_mem a.refl, List.mem_map_of_mem a.symm,
    List.mem_map_of_mem a.trans,List.mem_map_of_mem a.mem⟩

theorem EqEnv.push (a : EqEnv Γ) (p : HF.Formula n) : EqEnv (p :: Γ) :=
  ⟨.tail _ a.r,.tail _ a.s,.tail _ a.t,.tail _ a.m⟩

theorem EqEnv.fresh (a : EqEnv Γ) : EqEnv (Γ.map (rename Fin.succ)) :=
  ⟨List.mem_map_of_mem a.r,List.mem_map_of_mem a.s,List.mem_map_of_mem a.t,
    List.mem_map_of_mem a.m⟩

theorem EqEnv.next (a : EqEnv Γ) (p : HF.Formula (n+1)) :
    EqEnv (p :: Γ.map (rename Fin.succ)) := a.fresh.push p

namespace AtRank

abbrev D (k : Nat) (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) := Deriv Γ u k d

variable {k : Nat}

private theorem pad (a : D k Γ p d) (h : d ≤ e) : D k Γ p e :=
  a.enlarge le_rfl h

private theorem get (h : p ∈ Γ) : D k Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem ap (f : D k Γ (p.imp q) d) (a : D k Γ p e) : D k Γ q (max d e+1) :=
  (f.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem refl (room : 64 ≤ k) (a : EqEnv Γ) (x : Fin n) : D k Γ (.eq x x) 2 := by
  have h : Deriv Γ (.all (.eq 0 0)) 0 0 := .hyp a.r
  exact (h.allE x).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl

theorem symm (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x y) d) :
    D k Γ (.eq y x) (d+5) := by
  have h : Deriv Γ (.all (.all (.imp (.eq 1 0) (.eq 0 1)))) 0 0 := .hyp a.s
  have f : D k Γ (.imp (.eq x y) (.eq y x)) 4 :=
    ((h.allE x).allE y).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap f t) (by omega)

theorem trans (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x y) d) (r : D k Γ (.eq y z) e) :
    D k Γ (.eq x z) (max d e+8) := by
  have h : Deriv Γ (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))))) 0 0 :=
    .hyp a.t
  have f : D k Γ (.imp (.eq x y) (.imp (.eq y z) (.eq x z))) 6 :=
    (((h.allE x).allE y).allE z).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap (ap f t) r) (by omega)

theorem mem (room : 64 ≤ k) (a : EqEnv Γ) (t : D k Γ (.eq x u) d) (r : D k Γ (.eq y v) e) :
    D k Γ (.imp (.mem x y) (.mem u v)) (max d e+10) := by
  have h : Deriv Γ (.all (.all (.all (.all
    (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))))) 0 0 := .hyp a.m
  have f : D k Γ (.imp (.eq x u) (.imp (.eq y v) (.imp (.mem x y) (.mem u v)))) 8 :=
    ((((h.allE x).allE u).allE y).allE v).enlarge (le_trans (of_decide_eq_true rfl) room) le_rfl
  exact pad (ap (ap f t) r) (by omega)

theorem extra (p : HF.Formula n) (a : D k Γ q d) : D k (p :: Γ) q d :=
  a.weaken fun _ i => .tail _ i

private theorem impCongr {r s : HF.Formula n}
    (f : D k Γ (r.imp p) d) (g : D k Γ (q.imp s) e)
    (small : price ((p.imp q).imp (r.imp s)) ≤ k) :
    D k Γ ((p.imp q).imp (r.imp s)) (max d e+7) := by
  let Δ := r :: p.imp q :: Γ
  have h : D k Δ (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have t : D k Δ r 0 := get List.mem_cons_self
  have u := ap (extra r (extra (p.imp q) g)) (ap h (ap (extra r (extra (p.imp q) f)) t))
  apply u.impI.impI.enlarge
  · simp only [price,depth] at small ⊢
    omega
  · omega

private theorem allCongr {u v : HF.Formula (n+1)}
    (f : D k (Γ.map (rename Fin.succ)) (u.imp v) d)
    (small : price ((HF.Formula.all u).imp (.all v)) ≤ k) :
    D k Γ ((HF.Formula.all u).imp (.all v)) (d+9) := by
  have h : D k (HF.Formula.all u :: Γ) (.all u) 0 := get List.mem_cons_self
  have a := (extra (rename Fin.succ (.all u)) f).mp h.fresh
  apply (Deriv.allI (Δ:=HF.Formula.all u :: Γ) a).impI.enlarge
  · simp only [price,depth] at small ⊢
    omega
  · omega

def Agree (k : Nat) (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, D k Γ (.eq (ρ i) (τ i)) d ∧ D k Γ (.eq (τ i) (ρ i)) d

/-- Equality rewriting under arbitrary binders, at the caller's rank.
The charge is linear in depth and does not depend on the number of slots. -/
theorem congr (a : EqEnv Γ) (P : HF.Formula m) (small : 64 + 4 * depth P ≤ k)
    (ρ τ : Fin m → Fin n) (h : Agree k Γ ρ τ d) (pos : 2 ≤ d) :
    D k Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) := by
  have room : 64 ≤ k := by omega
  induction P generalizing n with
  | bot =>
    have b : D k (.bot :: Γ) .bot 0 := get List.mem_cons_self
    exact b.impI.enlarge (max_le le_rfl (le_trans (of_decide_eq_true rfl) room)) (by rw [depth]; omega)
  | eq i j =>
    have b : D k (.eq (ρ i) (ρ j) :: Γ) (.eq (ρ i) (ρ j)) 0 := get List.mem_cons_self
    have t := a.push (.eq (ρ i) (ρ j))
    have c := trans room t (extra _ (h i).2) (trans room t b (extra _ (h j).1))
    exact c.impI.enlarge (max_le le_rfl (le_trans (of_decide_eq_true rfl) room)) (by rw [depth]; omega)
  | mem i j =>
    exact pad (mem room a (h i).1 (h j).1) (by rw [depth]; omega)
  | imp P Q ih jh =>
    rw [depth] at small ⊢
    have b := ih a (by omega) τ ρ (fun i => (h i).symm)
    have c := jh a (by omega) ρ τ h
    rw [rename,rename]
    apply pad (impCongr b c ?_) (by omega)
    simp only [price,depth,depth_rename]
    omega
  | all P ih =>
    rw [depth] at small ⊢
    have t : Agree k (Γ.map (rename Fin.succ)) (Fin.cases 0 (Fin.succ ∘ ρ))
        (Fin.cases 0 (Fin.succ ∘ τ)) d := by
      refine Fin.cases ?_ (fun i => ?_)
      · exact ⟨pad (refl room a.fresh 0) pos,pad (refl room a.fresh 0) pos⟩
      · exact ⟨(h i).1.subst Fin.succ,(h i).2.subst Fin.succ⟩
    have b := ih a.fresh (by omega) _ _ t
    rw [rename,rename]
    apply pad (allCongr b ?_) (by omega)
    simp only [price,depth,depth_rename]
    omega

end AtRank

theorem EqEnv.refl (a : EqEnv Γ) (x : Fin n) : Pf Γ (.eq x x) 2 :=
  AtRank.refl (by decide) a x

theorem EqEnv.symm (a : EqEnv Γ) (t : Pf Γ (.eq x y) d) :
    Pf Γ (.eq y x) (d+5) :=
  AtRank.symm (by decide) a t

theorem EqEnv.trans (a : EqEnv Γ) (t : Pf Γ (.eq x y) d) (r : Pf Γ (.eq y z) e) :
    Pf Γ (.eq x z) (max d e+8) :=
  AtRank.trans (by decide) a t r

theorem EqEnv.mem (a : EqEnv Γ) (t : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e) :
    Pf Γ (.imp (.mem x y) (.mem u v)) (max d e+10) :=
  AtRank.mem (by decide) a t r

theorem extra (p : HF.Formula n) (a : Pf Γ q d) : Pf (p :: Γ) q d :=
  a.weaken fun _ i => .tail _ i

private theorem impCongr {r s : HF.Formula n}
    (f : Pf Γ (r.imp p) d) (g : Pf Γ (q.imp s) e)
    (small : depth ((p.imp q).imp (r.imp s)) ≤ 2^252 + 6) :
    Pf Γ ((p.imp q).imp (r.imp s)) (max d e+7) :=
  AtRank.impCongr f g (by unfold price K; omega)

private theorem allCongr {u v : HF.Formula (n+1)}
    (f : Pf (Γ.map (rename Fin.succ)) (u.imp v) d)
    (small : depth ((HF.Formula.all u).imp (.all v)) ≤ 2^252 + 6) :
    Pf Γ ((HF.Formula.all u).imp (.all v)) (d+9) :=
  AtRank.allCongr f (by unfold price K; omega)

def Agree (Γ : List (HF.Formula n)) (ρ τ : Fin m → Fin n) (d : Nat) :=
  ∀ i, Pf Γ (.eq (ρ i) (τ i)) d ∧ Pf Γ (.eq (τ i) (ρ i)) d

theorem EqEnv.congrFull (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 2^252)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  AtRank.congr a P (by unfold K; omega) ρ τ h pos

theorem EqEnv.congr (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 1024)
    (ρ τ : Fin m → Fin n) (h : Agree Γ ρ τ d) (pos : 2 ≤ d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+64+12*depth P) :=
  a.congrFull P (small.trans (by decide)) ρ τ h pos

/-- Substitution of equals, given one proof for each pair of corresponding free slots. -/
theorem EqEnv.substitute (a : EqEnv Γ) (P : HF.Formula m) (small : depth P ≤ 2^252)
    (ρ τ : Fin m → Fin n) (h : ∀ i, Pf Γ (.eq (ρ i) (τ i)) d) :
    Pf Γ ((rename ρ P).imp (rename τ P)) (d+69+12*depth P) :=
  a.congrFull P small ρ τ (d:=d+5)
    (fun i => ⟨pad (h i) (by omega),a.symm (h i)⟩) (by omega)

theorem EqEnv.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (a : EqEnv Γ) (i : Force.extend f Γ Δ) : EqEnv Δ :=
  ⟨i _ a.r,i _ a.s,i _ a.t,i _ a.m⟩

theorem EqEnv.weaken {Δ : List (HF.Formula n)}
    (a : EqEnv Γ) (i : ∀ p ∈ Γ, p ∈ Δ) : EqEnv Δ :=
  ⟨i _ a.r,i _ a.s,i _ a.t,i _ a.m⟩

end Q5Bounds.Frontend.SetProof.Order
end
